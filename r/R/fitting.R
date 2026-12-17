.fit_encode <- function(tag, value) .encode(odp_tags[[tag]], value)
.fit_pair <- function(left, right) .call("value_pair", left, right)
.fit_tuple <- function(values) {
    result <- .fit_encode("nat", 0)
    for (value in rev(c(list(.fit_encode("nat", length(values))), values)))
        result <- .fit_pair(value, result)
    result
}
.fit_terms <- function(terms) .fit_tuple(lapply(terms, function(term) .fit_encode("natList", term)))
.fit_design <- function(flags, responses, terms)
    .fit_pair(.fit_encode("natList", flags),
              .fit_pair(.fit_encode("natList", responses), .fit_terms(terms)))

moments_domain <- function(bounds, max_rows, fixed = TRUE, nonnegative = character(), schema = NULL) {
    columns <- names(bounds)
    if (!is.numeric(bounds) || is.null(columns) || anyNA(columns) || any(!nzchar(columns)) ||
        anyDuplicated(columns) || !all(nonnegative %in% columns))
        stop("expected named numeric bounds and declared nonnegative columns")
    factor <- NULL
    if (!is.null(schema)) {
        if (!is.list(schema) || !length(schema) || is.null(names(schema)) ||
            any(!nzchar(names(schema))) || anyDuplicated(names(schema)) || !all(names(schema) %in% columns))
            stop("expected named public factor schemas")
        factors <- list()
        for (name in columns[columns %in% names(schema)]) {
            column <- match(name, columns)
            spec <- schema[[name]]
            if (!is.na(bounds[column]) || !is.list(spec) || anyDuplicated(names(spec)) ||
                !all(names(spec) %in% c("levels", "reference", "other")))
                stop("declare the factor bound as NA and supply levels, reference (optional) and other")
            levels <- spec[["levels"]]
            if (!is.character(levels) || !length(levels) || anyNA(levels))
                stop("expected distinct public string levels")
            levels <- enc2utf8(levels)
            if (anyDuplicated(levels)) stop("expected distinct public string levels")
            lookup <- function(label) {
                if (!is.character(label) || length(label) != 1L || is.na(label) || !(label %in% levels))
                    stop("reference and fallback must be public levels")
                match(label, levels) - 1L
            }
            reference <- if (is.null(spec[["reference"]])) 0L else lookup(spec[["reference"]])
            factors[[length(factors)+1L]] <- list(shape = c(column - 1L, reference, lookup(spec[["other"]])),
                                                   name = columns[column], levels = levels)
            bounds[column] <- length(levels) - 1
            nonnegative <- union(nonnegative, columns[column])
        }
        factor <- if (length(factors) == 1L) factors[[1L]] else structure(factors, class = "odp_factor_set")
    }
    d <- .domain(.call("domain_moments", .fit_encode("natList", rep(1, length(bounds))),
                       .fit_encode("f64Array", bounds),
                       .fit_encode("natList", as.integer(columns %in% nonnegative)),
                       .word(max_rows), .flag(fixed)))
    d$columns <- columns
    d$factor <- factor
    d
}

.lm_factors <- function(factor) {
    if (is.null(factor)) list() else if (inherits(factor, "odp_factor_set")) unclass(factor) else list(factor)
}

grouped_moments_domain <- function(bounds, max_units, max_rows_per_unit,
                                   nonnegative = character(), schema = NULL) {
    rows <- moments_domain(bounds, max_units, fixed = FALSE, nonnegative, schema)
    domain <- .domain(.call("domain_shared_grouped_moments", rows$handle, .word(max_rows_per_unit)))
    domain$columns <- rows$columns
    domain$factor <- rows$factor
    domain$grouped <- TRUE
    domain
}

.lm_formula <- function(formula) {
    if (!inherits(formula, "formula") || length(formula) != 3L)
        stop("expected a two-sided linear formula")
    lhs <- formula[[2L]]
    responses <- if (is.call(lhs) && identical(lhs[[1L]], quote(cbind))) as.list(lhs)[-1L] else list(lhs)
    if (!length(responses) || !all(vapply(responses, is.symbol, TRUE)))
        stop("responses must be column names or cbind of column names")
    intercept <- TRUE
    terms <- list()
    person <- NULL
    iv <- NULL
    product <- function(expr) {
        if (is.symbol(expr)) return(list(as.character(expr)))
        if (is.call(expr) && length(expr) == 2L && identical(expr[[1L]], quote(`(`)))
            return(product(expr[[2L]]))
        if (is.call(expr) && length(expr) == 2L && identical(expr[[1L]], quote(factor)) &&
            is.symbol(expr[[2L]]) && is.null(names(as.list(expr))))
            return(list(list(factor = as.character(expr[[2L]]))))
        if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`:`)))
            return(c(product(expr[[2L]]), product(expr[[3L]])))
        stop("expected a column, factor(column), or an explicit product")
    }
    star_terms <- function(expr) {
        if (is.call(expr) && length(expr) == 2L && identical(expr[[1L]], quote(`(`)))
            return(star_terms(expr[[2L]]))
        if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`*`))) {
            a <- star_terms(expr[[2L]])
            b <- star_terms(expr[[3L]])
            return(c(a, b, unlist(lapply(a, function(x) lapply(b, function(y) c(x, y))), recursive=FALSE)))
        }
        list(product(expr))
    }
    add <- function(expr) {
        if (is.call(expr) && length(expr) == 2L && identical(expr[[1L]], quote(`(`))) {
            add(expr[[2L]])
        } else if (is.call(expr) && identical(expr[[1L]], quote(iv))) {
            if (!is.null(iv) || length(expr) != 3L || !is.symbol(expr[[2L]]))
                stop("expected one IV term with one endogenous column")
            instruments <- function(node) {
                if (is.symbol(node)) return(as.character(node))
                if (is.call(node) && length(node) == 3L && identical(node[[1L]], quote(`+`)))
                    return(c(instruments(node[[2L]]), instruments(node[[3L]])))
                stop("instruments must be named numeric columns")
            }
            iv <<- list(endogenous=as.character(expr[[2L]]), instruments=instruments(expr[[3L]]))
        } else if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`|`))) {
            if (!is.null(person) || !is.numeric(expr[[2L]]) || !identical(as.double(expr[[2L]]), 1) ||
                !is.symbol(expr[[3L]])) stop("specify one protected-person random intercept")
            person <<- as.character(expr[[3L]])
        } else if (is.numeric(expr) && length(expr) == 1L && !is.na(expr) && expr %in% c(0, 1)) {
            intercept <<- as.logical(expr)
        } else if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`+`))) {
            add(expr[[2L]])
            add(expr[[3L]])
        } else if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`-`)) &&
                   is.numeric(expr[[3L]]) && identical(as.double(expr[[3L]]), 1)) {
            add(expr[[2L]])
            intercept <<- FALSE
        } else if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`*`))) {
            terms <<- c(terms, star_terms(expr))
        } else {
            terms[[length(terms)+1L]] <<- product(expr)
        }
    }
    add(formula[[3L]])
    responses <- vapply(responses, as.character, "")
    if (!is.null(iv)) {
        controls <- unlist(lapply(terms, function(term) vapply(term, function(node)
            if (is.list(node)) node$factor else node, "")), use.names=FALSE)
        if (length(responses) != 1L || !is.null(person) || !length(iv$instruments) ||
            anyDuplicated(c(responses, iv$endogenous, iv$instruments)) ||
            any(c(iv$endogenous, iv$instruments) %in% controls)) stop("IV roles must be distinct numeric columns")
    }
    list(responses = responses, terms = terms, intercept = intercept, person = person, iv = iv)
}

.lm_iv_designs <- function(parsed) {
    if (is.null(parsed$iv)) return(list(reduced=parsed, structural=NULL))
    iv <- parsed$iv
    reduced <- structural <- parsed
    reduced$responses <- c(iv$endogenous, parsed$responses)
    reduced$terms <- c(parsed$terms, lapply(iv$instruments, list))
    structural$terms <- c(parsed$terms, list(list(iv$endogenous)))
    reduced$iv <- structural$iv <- NULL
    list(reduced=reduced, structural=structural)
}

.lm_refs <- function(columns, names) {
    if (!is.character(names) || anyNA(names)) stop("expected named numeric columns")
    ids <- match(names, columns)
    if (anyNA(ids)) stop("unknown public column: ", paste(names[is.na(ids)], collapse = ", "))
    as.vector(rbind(ids - 1L, rep(0L, length(ids))))
}
.lm_term_refs <- function(columns, terms) {
    if (!is.list(terms)) stop("expected a list of numeric product terms")
    lapply(terms, function(term) {
        if (is.matrix(term) && ncol(term) == 2L && is.numeric(term))
            as.vector(t(term))
        else .lm_refs(columns, term)
    })
}

.fit_factor_wire <- function(shape, levels)
    .fit_pair(.fit_encode("natList", shape),
              .fit_tuple(lapply(levels, function(label) .fit_encode("natList", label))))

.fit_factor <- function(factor) {
    if (inherits(factor, "odp_factor_set"))
        return(.fit_pair(.fit_encode("natList", 7L), .fit_tuple(lapply(.lm_factors(factor), .fit_factor))))
    .fit_factor_wire(factor$shape, lapply(c(factor$name, factor$levels), function(label)
        as.integer(charToRaw(enc2utf8(label)))))
}

.lm_codes <- function(x, factor) {
    code <- if (is.character(x) || is.factor(x)) match(as.character(x), factor$levels) - 1L
            else rep(NA_integer_, length(x))
    code[is.na(code)] <- factor$shape[3L]
    code
}

.lm_factor_records <- function(data, domain) {
    if (!is.null(domain$factor) && is.data.frame(data)) {
        data <- data[domain$columns]
        for (factor in .lm_factors(domain$factor)) {
            slot <- factor$shape[1L] + 1L
            data[[slot]] <- .lm_codes(data[[slot]], factor)
        }
    }
    data
}

.lm_with_domain <- function(computation, domain) {
    if (!is.null(domain$factor)) attr(computation, "factor_domain") <- domain
    computation
}

.fit_design_clip <- function(spec) {
    allowed <- c("radius", "center", "scale")
    if (!is.list(spec) || is.null(names(spec)) || anyDuplicated(names(spec)) ||
        !all(names(spec) %in% allowed) || !is.numeric(spec$radius) || length(spec$radius) != 1L)
        stop("design_clip needs a radius and optional ordered center and scale vectors")
    vector <- function(value) {
        if (is.null(value)) return(.fit_encode("nat", 0L))
        if (!is.numeric(value) || !is.null(dim(value)) || !is.null(names(value)))
            stop("design_clip center and scale must follow the normalized predictor order")
        .fit_encode("f64Array", value)
    }
    .fit_pair(.fit_encode("float", spec$radius),
              .fit_pair(vector(spec$center), vector(spec$scale)))
}
.lm_alpha <- function(alpha) {
    if (!is.numeric(alpha) || length(alpha) != 1L || !is.finite(alpha) || alpha < 0)
        stop("alpha must be finite and nonnegative")
    .fit_encode("f64Array", alpha)
}

# Native row request tags match the planner's public field/polynomial
# descriptions. All indices, widths and aliases are checked in Lean.
.lm_request <- function(request) {
    blocks <- request[[1L]]
    if (length(blocks)) {
        shapes <- lapply(blocks, `[[`, 1L)
        off <- vapply(blocks, `[[`, numeric(1), 2L)
        n <- length(blocks)
        args <- list(.fit_encode("f64Array", rep(1, n)),
                     .fit_encode("natList", lengths(shapes) - 1L),
                     .fit_encode("natList", unlist(lapply(shapes, tail, -1L))),
                     .fit_encode("natList", vapply(shapes, `[[`, numeric(1), 1L)),
                     .fit_encode("f64Array", off), .fit_encode("f64Array", rep(0, n)),
                     .fit_encode("f64Array", rep(0, n)))
        .fit_pair(.fit_encode("nat", 0L), .fit_arguments(args))
    } else .lm_polynomial_request(request[[2L]])
}

.fit_arguments <- function(args) {
    result <- .fit_encode("nat", 0L)
    for (arg in rev(args)) result <- .fit_pair(arg, result)
    result
}

.lm_polynomial_request <- function(terms) {
    .fit_pair(.fit_encode("nat", 1L), .fit_arguments(list(
        .fit_encode("natList", rep(1L, length(terms))),
        .fit_encode("f64Array", rep(1, length(terms))),
        .fit_encode("natList", lengths(terms) / 2L),
        .fit_encode("natList", unlist(terms, use.names = FALSE)))))
}

dp_moment_workload <- function(domain, terms = list(), input_metric = symmetric_distance(), requests = NULL) {
    space <- make_space(domain, input_metric)
    refs <- .lm_term_refs(domain$columns, terms)
    if (is.null(requests))
        return(.trans(.call("make_row_monomials", space$handle, .fit_terms(refs))))
    packed <- lapply(requests, .lm_request)
    if (length(refs)) packed <- c(packed, list(.lm_polynomial_request(refs)))
    .trans(.call("compile_row_moment_views", space$handle, .fit_tuple(packed)))
}

dp_moment_view <- function(transformation, release, domain, terms) {
    space <- make_space(domain, input_metric(transformation))
    if (!space_equal(space, input_space(transformation))) stop("expected the workload's declared domain")
    result <- .call("decode_row_monomials", .h(transformation, "odp_transformation"),
                    .fit_terms(.lm_term_refs(domain$columns, terms)), .fit_encode("f64Array", release))
    setNames(.decode(result), names(terms))
}

.lm_prepare <- function(parsed, domain, alpha, weight, response_gram, person) {
    columns <- domain$columns
    if (is.null(columns)) stop("expected a named moments domain")
    grouped <- isTRUE(domain$grouped)
    random <- !is.null(parsed$person)
    if (random && !identical(parsed$person, person))
        stop("the random intercept must use the explicitly declared protected person")
    if (grouped && (!is.character(person) || length(person) != 1L || is.na(person) || !nzchar(person) ||
                    person %in% columns)) stop("declare a distinct protected person column")
    if (!grouped && !is.null(person)) stop("use a whole-person domain with a declared protected person")
    if (random && (!is.null(weight) || alpha != 0 || length(parsed$responses) != 1L))
        stop("random intercept fits require unweighted single-response OLS")
    if (!is.null(weight) && length(weight) != 1L) stop("expected one scalar weight column")
    factors <- .lm_factors(domain$factor)
    factor_name <- vapply(factors, `[[`, "", "name")
    if (any(c(parsed$responses, weight) %in% factor_name))
        stop("the factor column cannot be a response or weight")
    used_factor <- character()
    normalize <- function(term) vapply(term, function(node) {
        if (is.list(node)) {
            if (!(node$factor %in% factor_name)) stop("factor() requires its declared public vocabulary")
            used_factor <<- union(used_factor, node$factor)
            return(node$factor)
        }
        if (node %in% factor_name) stop("the declared factor column requires factor()")
        node
    }, "")
    terms <- lapply(parsed$terms, normalize)
    factors <- Filter(function(f) f$name %in% used_factor, factors)
    factor <- if (!length(factors)) NULL else if (length(factors) == 1L) factors[[1L]] else
        structure(factors, class="odp_factor_set")
    if (grouped && length(factors) > 1L) stop("multiple factors require ordinary row fits")
    flags <- c(as.integer(parsed$intercept), .lm_refs(columns, if (is.null(weight)) character() else weight),
               if (.flag(response_gram)) 1L)
    spec <- .fit_design(flags, .lm_refs(columns, parsed$responses), .lm_term_refs(columns, terms))
    if (length(factors)) spec <- .fit_pair(spec, .fit_factor(factor))
    config <- .fit_encode("float", alpha)
    list(parsed=parsed, columns=columns, domain=domain, grouped=grouped, random=random,
         factors=factors, factor=factor, spec=spec, config=config)
}

.lm_adapter <- function(prepared, design) {
    columns <- prepared$columns
    factors <- prepared$factors
    factor <- prepared$factor
    parsed <- prepared$parsed
    encoded_factor <- length(factors) > 0L
    terms <- design[[2L]][[2L]]
    term_columns <- lapply(terms, function(term) {
        ids <- term[seq(1, length(term), by = 2)] + 1L
        labels <- columns[ids]
        if (encoded_factor && any(ids > length(columns))) {
            j <- which(ids > length(columns))
            for (k in j) {
                f <- factors[[ids[k] - length(columns)]]
                labels[k] <- paste0("factor(", f$name, ")[", f$levels[term[2L*k] + 1L], "]")
            }
        }
        labels
    })
    list(columns=columns, domain=prepared$domain, factor=if (encoded_factor) factor else NULL,
         terms=terms, term_columns=term_columns, responses=parsed$responses, intercept=parsed$intercept,
         random=prepared$random, input_metric=prepared$input_metric,
         request=.fit_pair(prepared$spec, prepared$config))
}

dp_lm_plan <- function(formula, domain, alpha = 0, weight = NULL, input_metric = symmetric_distance(),
                       transformation = NULL, extra = list(), response_gram = FALSE,
                       design_clip = NULL, design_rows = NULL, person = NULL) {
    .lm_alpha(alpha)
    named <- is.list(formula) && !inherits(formula, "formula")
    if (named && (!length(formula) || is.null(names(formula)) || any(!nzchar(names(formula))) || anyDuplicated(names(formula))))
        stop("expected a named list of formulas")
    parsed <- if (named) lapply(formula, .lm_formula) else .lm_formula(formula)
    single_iv <- !named && !is.null(parsed$iv)
    if (named || single_iv) {
        if (isTRUE(domain$grouped) || !is.null(person))
            stop("named and IV formula plans require an ordinary row domain")
        equations <- if (named) parsed else list(iv=parsed)
        designs <- lapply(equations, .lm_iv_designs)
        if (any(vapply(designs, function(d) !is.null(d$structural), TRUE)) &&
            (!is.null(weight) || alpha != 0 || !is.null(design_clip)))
            stop("IV requires unweighted unpenalized ordinary rows without design clipping")
        prepare <- function(parsed) {
            p <- .lm_prepare(parsed, domain, alpha, weight, response_gram, person)
            if (!is.null(design_clip)) p$config <- .fit_pair(p$config, .fit_design_clip(design_clip))
            p$request <- .fit_pair(p$spec, p$config)
            p$input_metric <- input_metric
            p
        }
        primary <- lapply(designs, function(d) prepare(d$reduced))
        output <- Map(function(p, d) if (is.null(d$structural)) p else prepare(d$structural), primary, designs)
        requests <- Map(function(p, parsed) {
            if (is.null(parsed$iv)) return(p$request)
            controls <- prepare(parsed)
            refs <- .lm_refs(domain$columns, c(parsed$iv$endogenous, parsed$iv$instruments))
            .fit_pair(controls$spec, .fit_pair(.fit_encode("natList", 8L), .fit_encode("natList", refs)))
        }, primary, equations)
        args <- .fit_pair(.fit_encode("natList", c(0,0,as.integer(response_gram))),
                          .fit_pair(.fit_tuple(list()), .fit_tuple(requests)))
        space <- make_space(domain, input_metric)
        info <- tryCatch(.call("fit_plan_info", space$handle, args, 2L), error=function(e) {
            if (any(vapply(primary, function(p) length(p$factors) > 1L, TRUE)))
                stop("invalid fit plan; multiple factors require an intercept and hierarchical interactions")
            stop(e)
        })
        schema <- .call("value_first", info)
        checked <- .decode(.call("value_first", .call("value_second", info)))
        results <- Map(.lm_adapter, output, checked)
        tag <- .decode(schema)
        factor_tag <- tag[[1L]][[1L]] == 4
        base <- if (factor_tag) tag[[2L]][[1L]] else tag
        mapped <- factor_tag || base[[1L]][[1L]] == 3 || identical(as.integer(tag[[1L]]), c(6L,1L))
        if (is.null(transformation)) {
            if (!is.null(design_rows)) stop("supply design_rows when binding an existing mapped workload")
            bound <- .call("make_fit_layout", space$handle, schema, .fit_terms(.lm_term_refs(domain$columns, extra)))
            design_rows <- if (mapped) .lm_with_domain(.trans(.call("make_design_rows", space$handle, schema)), domain)
        } else {
            if (length(extra)) stop("include all extra terms when compiling the existing workload")
            if (mapped != !is.null(design_rows)) stop("a configured formula requires its certified design_rows for binding")
            bound <- if (mapped) .call("bind_mapped_fit_layout", .h(design_rows, "odp_transformation"),
                                       .h(transformation, "odp_transformation"), schema)
                     else .call("bind_fit_layout", .h(transformation, "odp_transformation"), schema)
        }
        mapped_requests <- .decode(.call("value_second", .call("value_second", info)))
        return(list(bound=bound, transformation=.lm_with_domain(.trans(bound), domain),
                    columns=domain$columns, domain=domain, alpha=alpha, weight=weight, person=person,
                    design_clip=design_clip, response_gram=response_gram, joint=results, requests=args,
                    design_rows=design_rows, mapped_requests=mapped_requests,
                    iv_single=single_iv, iv_reduced=if (single_iv) primary[[1L]] else NULL))
    }
    prepared <- .lm_prepare(parsed, domain, alpha, weight, response_gram, person)
    columns <- prepared$columns
    grouped <- prepared$grouped
    random <- prepared$random
    factors <- prepared$factors
    factor <- prepared$factor
    spec <- prepared$spec
    if (grouped && (!is.null(design_clip) || !is.null(design_rows) || !is.null(transformation) || length(extra)))
        stop("grouped formula plans use the checked equality workload directly")
    space <- make_space(domain, input_metric)
    if (grouped) {
        bytes <- function(name) .fit_encode("natList", as.integer(charToRaw(enc2utf8(name))))
        labels <- .fit_pair(bytes(person), .fit_tuple(lapply(columns, bytes)))
        settings <- .fit_pair(.fit_encode("bool", random), labels)
        bound <- .call("make_grouped_linear_layout", space$handle, spec, settings)
        transformation <- .trans(bound)
        tag <- .decode(.call("value_first", .call("moment_views", bound)))[[2L]][[2L]]
        encoded_factor <- tag[[1L]][[1L]] == 4
        base <- if (encoded_factor) tag[[2L]][[1L]] else tag
        design <- base[[2L]][[2L]]
        mapped <- FALSE
        requests <- list()
    } else {
        config <- .fit_encode("float", alpha)
        if (!is.null(design_clip)) config <- .fit_pair(config, .fit_design_clip(design_clip))
        requests <- .fit_pair(.fit_encode("natList", c(0, 0, as.integer(response_gram))),
                              .fit_pair(.fit_tuple(list()), .fit_tuple(list(.fit_pair(spec, config)))))
        info <- tryCatch(.call("fit_plan_info", space$handle, requests, 2L), error=function(e) {
            if (length(factors) > 1L)
                stop("invalid fit plan; multiple factors require an intercept and hierarchical interactions")
            stop(e)
        })
        schema <- .call("value_first", info)
        tag <- .decode(schema)
        encoded_factor <- tag[[1L]][[1L]] == 4
        base <- if (encoded_factor) tag[[2L]][[1L]] else tag
        clipped <- base[[1L]][[1L]] == 3
        mapped <- encoded_factor || clipped
        source <- if (clipped) base[[2L]][[1L]] else base
        design <- source[[2L]][[2L]]
        if (is.null(transformation)) {
            if (!is.null(design_rows)) stop("supply design_rows when binding an existing mapped workload")
            bound <- .call("make_fit_layout", space$handle, schema, .fit_terms(.lm_term_refs(columns, extra)))
            transformation <- .trans(bound)
            if (mapped) design_rows <- .trans(.call("make_design_rows", space$handle, schema))
        } else {
            if (length(extra)) stop("include all extra terms when compiling the existing workload")
            if (mapped != !is.null(design_rows)) stop("a configured formula requires its certified design_rows for binding")
            if (mapped) {
                bound <- .call("bind_mapped_fit_layout", .h(design_rows, "odp_transformation"),
                               .h(transformation, "odp_transformation"), schema)
                transformation <- .trans(bound)
            } else {
                if (!space_equal(space, input_space(transformation))) stop("incompatible workload input space")
                bound <- .call("bind_fit_layout", .h(transformation, "odp_transformation"), schema)
            }
        }
        requests <- .decode(.call("value_second", .call("value_second", info)))
    }
    adapter <- .lm_adapter(prepared, design)
    list(transformation = .lm_with_domain(transformation, domain), bound = bound, alpha = alpha,
         columns = columns, domain = domain, factor = if (encoded_factor) factor else NULL,
         terms = adapter$terms, term_columns = adapter$term_columns, responses = parsed$responses, intercept = parsed$intercept,
         design_rows = if (mapped) .lm_with_domain(design_rows, domain),
         mapped_requests = requests, person = person, random = random, weight = weight,
         design_clip = design_clip, response_gram = response_gram,
         request = if (!grouped) .fit_pair(spec, config) else NULL)
}

.lm_state <- function(plan, value) {
    variance <- NULL
    if (isTRUE(plan$random)) {
        parts <- value[[2L]]
        status <- c("unavailable_counts", "unavailable_design", "boundary", "interior")[parts[[1L]] + 1L]
        estimates <- parts[[2L]]
        variance <- list(status = status, person = estimates[1L], residual = estimates[2L])
        value <- value[[1L]]
    }
    schema <- value[[1L]]
    value <- value[[2L]]
    coefficients <- do.call(cbind, value[[2L]][[2L]])
    intercept <- value[[2L]][[1L]]
    labels <- vapply(plan$term_columns, paste, "", collapse = ":")
    if (plan$intercept) {
        coefficients <- rbind(intercept, coefficients)
        labels <- c("(Intercept)", labels)
    }
    dimnames(coefficients) <- list(labels, plan$responses)
    structure(list(coefficients = coefficients, rank = value[[1L]], native = value, schema = schema, variance_components = variance,
                   columns = plan$columns, terms = plan$terms, term_columns = plan$term_columns,
                   factor = plan$factor),
              class = "odp_linear_state")
}

coef.odp_linear_state <- function(object, ...) {
    if (ncol(object$coefficients) == 1L)
        setNames(as.vector(object$coefficients), rownames(object$coefficients))
    else object$coefficients
}

.lm_native_state <- function(object) {
    .fit_pair(.fit_encode("nat", object$rank), .fit_pair(
        .fit_encode("f64Array", object$native[[2L]][[1L]]),
        .fit_tuple(lapply(object$native[[2L]][[2L]], function(b) .fit_encode("f64Array", b)))))
}

dp_lm_predict_rows <- function(object, domain, input_metric = symmetric_distance()) {
    if (!inherits(object, "odp_linear_state")) stop("expected a released linear state")
    terms <- object$terms
    factor <- object$factor
    if (!is.null(factor)) {
        used <- unique(unlist(lapply(terms, function(term) term[seq(1, length(term), by = 2)] + 1L)))
        used <- used[used <= length(object$columns)]
        declared <- .lm_factors(domain$factor)
        if (!all(vapply(.lm_factors(factor), function(f) any(vapply(declared, identical, TRUE, f)), TRUE)) ||
            !identical(domain$columns[used], object$columns[used]))
            stop("prediction requires the fitted factor vocabulary and predictor positions")
        terms <- lapply(terms, function(term) {
            fields <- seq(1, length(term), by = 2)
            mapped <- fields[term[fields] >= length(object$columns)]
            term[mapped] <- term[mapped] - length(object$columns) + length(domain$columns)
            term
        })
    }
    value <- .fit_terms(terms)
    if (!is.null(factor)) value <- .fit_pair(value, .fit_factor(factor))
    space <- make_space(domain, input_metric)
    .lm_with_domain(.trans(.call("make_estimator_inference", space$handle, .fit_encode("natList", 2L),
                                 .lm_native_state(object), value)), domain)
}

predict.odp_linear_state <- function(object, newdata, ...) {
    factor <- object$factor
    used <- unique(unlist(lapply(object$terms, function(term) term[seq(1, length(term), by = 2)] + 1L)))
    used <- object$columns[used[used <= length(object$columns)]]
    if (!is.data.frame(newdata) || !all(used %in% names(newdata)) ||
        !all(vapply(newdata[used], is.numeric, TRUE))) stop("expected public numeric predictor columns")
    fields <- lapply(object$columns, function(col) if (col %in% used) newdata[[col]] else NULL)
    if (!is.null(factor)) {
        for (f in .lm_factors(factor)) {
            slot <- f$shape[1L] + 1L
            col <- object$columns[slot]
            if (!(col %in% names(newdata))) stop("expected the declared factor predictor column")
            fields[[slot]] <- .lm_codes(newdata[[col]], f)
        }
    }
    rows <- lapply(seq_len(nrow(newdata)), function(i) .fit_tuple(lapply(fields, function(field)
        .fit_encode("f64Array", if (is.null(field)) numeric() else field[[i]]))))
    state <- .lm_native_state(object)
    terms <- .fit_terms(object$terms)
    if (!is.null(factor)) terms <- .fit_pair(terms, .fit_factor(factor))
    values <- .decode(.call("apply_linear_fit", state, terms, .fit_tuple(rows)))
    out <- matrix(as.numeric(unlist(values)), nrow = nrow(newdata), ncol = ncol(object$coefficients), byrow = TRUE,
                  dimnames = list(NULL, colnames(object$coefficients)))
    if (ncol(out) == 1L) out[, 1L] else out
}

.lm_scale <- function(scale) {
    if (!is.numeric(scale) || length(scale) != 1L || !is.finite(scale) || scale < 0)
        stop("Gaussian scale must be finite and nonnegative")
    as.double(scale)
}

.lm_fit_noise <- function(plan, scale) {
    views <- .call("moment_views", plan$bound)
    rows <- .call("value_second", views)
    first <- function(x) .call("value_first", x)
    second <- function(x) .call("value_second", x)
    map_values <- function(xs, f) lapply(seq_len(.status("value_list_len", xs)), function(i)
        f(.call("value_list_get", xs, .word(i - 1L))))
    entries <- map_values(rows, function(row) map_values(row, function(entry) {
        ratio <- second(entry)
        parts <- .decode(.call("value_radius_parts", second(ratio)))
        list(index = .decode(first(entry)), negative = .decode(first(ratio)),
             numerator = parts[[1L]], denominator = parts[[2L]])
    }))
    width <- .decode(.call("space_size", output_space(.trans(plan$bound))$handle))
    list(size = width, rows = entries, scale = scale)
}

.lm_released <- function(value, noise, columns) {
    joint <- value[[1L]][[1L]][[1L]] == 6
    summary <- if (joint) NULL else .decode(.call("fit_moment_summary", .lm_tagged(value)))
    as_matrix <- function(rows) {
        if (is.null(rows)) return(NULL)
        if (!length(rows)) return(matrix(numeric(), 0L, 0L))
        do.call(rbind, rows)
    }
    if (!joint) {
        summary[c(5L, 7L, 8L)] <- lapply(summary[c(5L, 7L, 8L)], as_matrix)
        names(summary) <- c("mass", "mass_is_public", "feature_sums", "feature_squares",
                            "feature_gram", "response_sums", "feature_response", "response_gram")
    }
    names(value) <- c("schema", "statistics")
    base <- value$schema
    people <- NULL
    if (base[[1L]][[1L]] == 5) {
        if (base[[1L]][[4L]] == 1) people <- tail(value$statistics, 1L)
        base <- base[[2L]][[2L]]
    }
    if (identical(as.integer(base[[1L]]), c(6L,1L))) base <- base[[2L]][[1L]]
    if (base[[1L]][[1L]] == 4) base <- base[[2L]][[1L]]
    coordinates <- if (base[[1L]][[1L]] == 3) "mapped" else "original"
    structure(c(value, list(summary = summary, noise = noise, nonempty_people = people,
                            coordinate_system = coordinates, columns = columns)), class = "odp_linear_moments")
}

dp_lm_measurement <- function(plan, scale, retain_moments = FALSE) {
    retain_moments <- .flag(retain_moments)
    scale <- .lm_scale(scale)
    if (!is.null(plan$joint)) {
        return(.lm_with_domain(.measure(.call("make_fit", plan$bound, plan$requests, .bits(scale), retain_moments),
            function(value) {
                if (is.null(value)) stop("linear reconstruction failed after release")
                states <- if (retain_moments) value[[1L]][[2L]] else value[[2L]]
                moments <- if (retain_moments) .lm_released(value[[2L]], .lm_fit_noise(plan, scale), plan$columns)
                models <- .lm_joint_states(plan, states)
                if (retain_moments) list(model=models, moments=moments)
                else models
            }), plan$domain))
    }
    .lm_with_domain(.measure(.call("make_linear_fit", plan$bound, .lm_alpha(plan$alpha), .bits(scale), retain_moments),
             function(value) {
                 if (is.null(value)) stop("linear reconstruction failed after release")
                 if (retain_moments) {
                     list(model = .lm_state(plan, value[[1L]][[1L]]),
                          moments = .lm_released(value[[2L]], .lm_fit_noise(plan, scale), plan$columns))
                 } else .lm_state(plan, value[[1L]])
             }), plan$domain)
}

.lm_joint_states <- function(plan, states) {
    models <- Map(function(p, value) if (is.null(value)) NULL else .lm_state(p, value), plan$joint, states)
    if (isTRUE(plan$iv_single)) models[[1L]] else models
}

unit_of <- function(contributions = NULL, changes = NULL, absolute = NULL, l1 = NULL, l2 = NULL,
                    local = NULL, identifier = NULL, ordered = FALSE, U = NULL) {
    values <- list(contributions, changes, absolute, l1, l2, local)
    if (sum(!vapply(values, is.null, logical(1))) != 1L) stop("specify exactly one distance")
    if (!is.null(identifier) || isTRUE(ordered)) stop("identifier and ordered metrics are not supported")
    if (!is.null(contributions) || !is.null(changes)) {
        if (!is.null(U)) stop("U is only supported for numeric distances")
        count <- if (is.null(changes)) contributions else changes
        if (!is.numeric(count) || length(count) != 1L || !is.finite(count) ||
            count < 0 || count != trunc(count)) stop("expected a nonnegative row count")
        distance <- if (is.null(changes)) count else 2*count
        .word(distance)
        return(list(metric = symmetric_distance(), distance = distance))
    }
    if (!is.null(local)) {
        if (!is.logical(local) || length(local) != 1L || is.na(local) || !is.null(U))
            stop("local must be a Boolean and the only parameter")
        return(list(metric = discrete_distance(), distance = as.integer(local)))
    }
    value <- Filter(Negate(is.null), list(absolute, l1, l2))[[1L]]
    if (!is.numeric(value) || length(value) != 1L || !is.finite(value) || value < 0)
        stop("expected a finite nonnegative distance")
    type <- if (!is.null(U)) U else if (is.integer(value)) "Nat" else "f64"
    constructor <- if (!is.null(absolute)) absolute_distance else if (!is.null(l1)) l1_distance else l2_distance
    list(metric = constructor(type), distance = value)
}

loss_of <- function(epsilon = NULL, delta = NULL, rho = NULL) {
    if (is.null(epsilon) == is.null(rho)) stop("specify exactly one of epsilon and rho")
    value <- if (is.null(epsilon)) rho else epsilon
    kind <- if (is.null(epsilon)) "zCDP" else "approx_dp"
    if (length(value) == 1L && is.numeric(value) && is.infinite(value) && value > 0 &&
        (is.null(delta) || identical(as.double(delta), 0)))
        return(structure(list(kind = kind), class = "odp_unbounded_budget"))
    do.call(privacy_budget, setNames(list(c(value, if (is.null(delta)) 0 else delta)), kind))
}

dp_lm <- function(formula, data, privacy_unit, privacy_loss, domain = NULL,
                  bounds = NULL, max_rows = NULL, alpha = 0, weight = NULL, design_clip = NULL, schema = NULL,
                  person = NULL, max_units = NULL, max_rows_per_unit = NULL, response_gram = FALSE,
                  retain_moments = FALSE) {
    unit <- unit_of(contributions = privacy_unit$distance)
    if (!identical(privacy_unit$metric, unit$metric)) stop("expected symmetric distance")
    distance <- unit$distance
    budget <- privacy_loss
    if (!inherits(budget, "odp_budget") || !budget$kind %in% c("approx_dp", "zCDP"))
        stop("expected an approximate DP or zCDP allowance")
    if (budget$kind == "approx_dp" && budget$parameters[2L] == 0)
        stop("Gaussian fitting requires positive delta for epsilon-DP")
    if (is.null(domain)) {
        if (is.null(bounds)) stop("supply a domain or public bounds")
        nonnegative <- if (is.null(weight)) character() else weight
        if (is.null(person)) {
            if (is.null(max_rows) || !is.null(max_units) || !is.null(max_rows_per_unit))
                stop("supply max_rows for a row fit")
            domain <- moments_domain(bounds, max_rows, fixed = FALSE, nonnegative = nonnegative, schema = schema)
        } else {
            if (!is.null(max_rows) || is.null(max_units) || is.null(max_rows_per_unit))
                stop("supply public max_units and max_rows_per_unit for protected people")
            domain <- grouped_moments_domain(bounds, max_units, max_rows_per_unit, nonnegative, schema)
        }
    } else if (!is.null(bounds) || !is.null(max_rows) || !is.null(schema) ||
               !is.null(max_units) || !is.null(max_rows_per_unit)) stop("supply a domain or public bounds and caps")
    space <- make_space(domain, unit$metric)
    if (!is.null(.odp("space_size", space$handle)) && distance %% 2 != 0)
        stop("fixed-size row replacement requires an even edit distance")
    plan <- dp_lm_plan(formula, domain, alpha, weight, unit$metric, response_gram = response_gram,
                       design_clip = design_clip, person = person)
    make <- function(scale) dp_lm_measurement(plan, scale, retain_moments)
    measurement <- make(0)
    if (!check(measurement, distance, budget)) {
        if (all(budget$parameters == 0)) stop("the declared allowance cannot cover this fitting measurement")
        measurement <- binary_search_chain(make, distance, budget)
    }
    if (!check(measurement, distance, budget)) stop("fitting measurement exceeds the privacy allowance")
    if (is.data.frame(data)) {
        if (!all(plan$columns %in% names(data)) || anyDuplicated(names(data)))
            stop("expected distinct declared design columns")
        if (isTRUE(domain$grouped)) {
            if (!(person %in% names(data)) || anyNA(data[[person]]))
                stop("expected a nonmissing protected person column")
            groups <- split(seq_len(nrow(data)), match(data[[person]], unique(data[[person]])))
            rows <- .lm_factor_records(data[plan$columns], domain)
            data <- lapply(groups, function(group) lapply(group, function(i)
                list(integer(), as.list(rows[i, , drop = FALSE]))))
        } else data <- data[plan$columns]
    }
    result <- invoke(measurement, data)
    if (.flag(retain_moments)) {
        result$plan <- plan
        class(result) <- "odp_retained_linear_fit"
    }
    result
}

dp_lm_moments <- function(plan, release, scale = NULL) {
    if (!is.null(scale)) scale <- .lm_scale(scale)
    value <- .decode(.call("decode_fit_moment_release", plan$bound, .fit_encode("f64Array", release)))
    .lm_released(value, .lm_fit_noise(plan, scale), plan$columns)
}

.lm_schema_value <- function(schema) {
    header <- .fit_encode("natList", schema[[1L]])
    payload <- schema[[2L]]
    if (identical(as.integer(schema[[1L]]), c(6L,1L)))
        return(.fit_pair(header, .fit_pair(.lm_schema_value(payload[[1L]]),
                                          .fit_tuple(lapply(payload[[2L]], .lm_schema_value)))))
    if (schema[[1L]][[1L]] == 6)
        return(.fit_pair(header, .fit_tuple(lapply(payload, .lm_schema_value))))
    if (schema[[1L]][[1L]] == 5) {
        names <- .fit_pair(.fit_encode("natList", payload[[1L]][[1L]]),
                           .fit_tuple(lapply(payload[[1L]][[2L]], function(name) .fit_encode("natList", name))))
        return(.fit_pair(header, .fit_pair(names, .lm_schema_value(payload[[2L]]))))
    }
    if (schema[[1L]][[1L]] == 4) {
        factor <- payload[[2L]]
        encoded <- if (identical(as.integer(factor[[1L]]), 7L))
            .fit_pair(.fit_encode("natList", 7L), .fit_tuple(lapply(factor[[2L]], function(f)
                .fit_factor_wire(f[[1L]], f[[2L]])))) else .fit_factor_wire(factor[[1L]], factor[[2L]])
        return(.fit_pair(header, .fit_pair(.lm_schema_value(payload[[1L]]),
                                          encoded)))
    }
    if (schema[[1L]][[1L]] == 3) {
        clip <- payload[[2L]]
        config <- list(radius = clip[[1L]], center = clip[[2L]][[1L]], scale = clip[[2L]][[2L]])
        return(.fit_pair(header, .fit_pair(.lm_schema_value(payload[[1L]]), .fit_design_clip(config))))
    }
    fields <- .fit_tuple(lapply(payload[[1L]], function(field)
        .fit_pair(.fit_encode("natList", field[[1L]]), .fit_encode("radius", field[[2L]]))))
    design <- payload[[2L]]
    .fit_pair(header, .fit_pair(fields, .fit_design(design[[1L]], design[[2L]][[1L]], design[[2L]][[2L]])))
}

.lm_tagged <- function(moments) {
    .fit_pair(.lm_schema_value(moments[[1L]]), .fit_encode("f64Array", moments[[2L]]))
}

.lm_refit_plan <- function(fit, formula, response_gram) {
    plan <- fit$plan
    if (is.null(formula)) {
        if (!is.null(response_gram)) stop("supply a target formula when changing its response Gram")
        return(plan)
    }
    dp_lm_plan(formula, plan$domain, weight = plan$weight, input_metric = input_metric(plan$transformation),
               response_gram = if (is.null(response_gram)) plan$response_gram else response_gram,
               design_clip = plan$design_clip, person = plan$person)
}

dp_lm_refit <- function(plan, moments = NULL, alpha = NULL, formula = NULL, response_gram = NULL) {
    if (inherits(plan, "odp_retained_linear_fit")) {
        moments <- plan$moments
        plan <- .lm_refit_plan(plan, formula, response_gram)
    } else if (!is.null(formula) || !is.null(response_gram)) stop("supply a retained fit or an explicit target plan")
    if (!inherits(moments, "odp_linear_moments")) stop("expected tagged linear moments")
    if (!identical(plan$columns, moments$columns)) stop("incompatible named columns in linear moments")
    if (is.null(alpha)) alpha <- plan$alpha
    if (!is.numeric(alpha) || !length(alpha) || any(!is.finite(alpha)) || any(alpha < 0))
        stop("alpha must contain finite nonnegative penalties")
    if (!is.null(plan$joint)) {
        if (length(alpha) != 1L || alpha != plan$alpha) stop("supply a target formula for a penalty refit")
        states <- .decode(.call("fit_plan_released_moments", plan$bound, .lm_tagged(moments), plan$requests))[[2L]]
        return(.lm_joint_states(plan, states))
    }
    if (isTRUE(plan$random) && any(alpha != 0)) stop("random intercept fits require unweighted OLS")
    result <- .decode(.call("refit_linear", plan$bound, .lm_tagged(moments), .fit_encode("f64Array", alpha)))
    states <- lapply(result, function(value) .lm_state(plan, value))
    if (length(states) == 1L) states[[1L]] else states
}

.lm_projection_target <- function(plan) {
    if (!is.null(plan$bound)) return(plan)
    space <- make_space(plan$domain, plan$input_metric)
    args <- .fit_pair(.fit_encode("natList", c(0,0,0)),
                      .fit_pair(.fit_tuple(list()), .fit_tuple(list(plan$request))))
    schema <- .call("value_first", .call("fit_plan_info", space$handle, args, 0L))
    plan$bound <- .call("make_fit_layout", space$handle, schema, .fit_terms(list()))
    plan
}

dp_lm_project <- function(plan, moments = NULL, formula = NULL, response_gram = NULL) {
    if (inherits(plan, "odp_retained_linear_fit")) {
        moments <- plan$moments
        plan <- .lm_refit_plan(plan, formula, response_gram)
    } else if (!is.null(formula) || !is.null(response_gram)) stop("supply a retained fit or an explicit target plan")
    if (!inherits(moments, "odp_linear_moments")) stop("expected tagged linear moments")
    if (!identical(plan$columns, moments$columns)) stop("incompatible named columns in linear moments")
    if (isTRUE(plan$iv_single)) plan <- plan$iv_reduced
    plan <- .lm_projection_target(plan)
    result <- .decode(.call("project_fit_moments", plan$bound, .lm_tagged(moments)))
    noise <- moments$noise
    if (!is.null(noise)) noise$rows <- noise$rows[result[[2L]] + 1L]
    .lm_released(result[[1L]], noise, plan$columns)
}

dp_lm_residual_crossproducts <- function(moments, model = NULL) {
    if (inherits(moments, "odp_retained_linear_fit")) {
        fit <- moments
        plan <- fit$plan
        if (!is.null(plan$joint)) {
            if (isTRUE(plan$iv_single)) {
                if (!is.null(model)) stop("the standalone IV fit has no named equation")
                index <- 1L
                model <- fit$model
            } else {
                if (!is.character(model) || length(model) != 1L || is.na(model) ||
                    !(model %in% names(fit$model))) stop("select a fitted equation by name")
                index <- match(model, names(fit$model))
                model <- fit$model[[index]]
            }
            if (is.null(model)) stop("the selected IV fit is unavailable")
            target <- plan$joint[[index]]
            moments <- dp_lm_project(target, fit$moments)
        } else {
            model <- fit$model
            moments <- fit$moments
        }
    }
    if (!inherits(moments, "odp_linear_moments") || !inherits(model, "odp_linear_state"))
        stop("expected retained linear moments and a fitted linear state")
    if (is.null(moments$summary$response_gram)) stop("residual cross-products require the response Gram")
    if (is.null(model$schema)) stop("fitted state has no design identity; refit it from tagged moments")
    if (!identical(moments$columns, model$columns)) stop("fitted state has an incompatible design for these moments")
    state <- .fit_pair(.lm_schema_value(model$schema), .lm_native_state(model))
    rows <- .decode(.call("fit_residual_crossproducts", .lm_tagged(moments), state))
    if (is.null(rows)) stop("fitted state has an incompatible design for these moments")
    labels <- colnames(model$coefficients)
    out <- do.call(rbind, rows)
    dimnames(out) <- list(labels, labels)
    out
}
