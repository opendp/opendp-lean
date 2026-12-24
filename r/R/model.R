# One model over the moment table (MOMENT_MODEL_DESIGN.md, "Host surface").
# The R twin of python/opendp/model.py: the same JSON specification and the
# same native exports. Parsing, planning, compiling and fitting happen in Lean;
# this file packs data frames, writes the specification, calibrates the scale
# and reads the JSON states back.

# JSON, written and read without dependencies. Length-one atomic values are
# scalars; wrap a vector in as.list() to force an array.
.json_write <- function(x) {
    if (is.null(x)) return("null")
    if (is.list(x)) {
        if (!is.null(names(x))) {
            keys <- vapply(names(x), .json_string, "")
            return(paste0("{", paste0(keys, ":", vapply(x, .json_write, ""), collapse = ","), "}"))
        }
        return(paste0("[", paste0(vapply(x, .json_write, ""), collapse = ","), "]"))
    }
    if (length(x) != 1L) return(.json_write(as.list(x)))
    if (is.logical(x)) return(if (is.na(x)) "null" else if (x) "true" else "false")
    if (is.character(x)) return(.json_string(x))
    if (is.numeric(x)) {
        if (!is.finite(x)) stop("JSON numbers must be finite")
        # The shortest of 15 or 17 digits that reads back as x: Lean reads the
        # decimal exactly, so 0.1 means 1/10.
        s <- sprintf("%.15g", x)
        if (as.numeric(s) != x) s <- sprintf("%.17g", x)
        return(s)
    }
    stop("unsupported JSON value")
}
.json_string <- function(s) {
    s <- gsub("\\", "\\\\", enc2utf8(s), fixed = TRUE)
    s <- gsub("\"", "\\\"", s, fixed = TRUE)
    s <- gsub("\n", "\\n", s, fixed = TRUE)
    paste0("\"", s, "\"")
}

# A decimal number exactly. The native side writes binary floats as their
# exact decimals D * 10^-K, which are m * 2^-K with m = D / 5^K; R's own
# decimal parser is not correctly rounded, so divide the digits exactly.
.json_number <- function(text) {
    negative <- startsWith(text, "-")
    if (negative) text <- substring(text, 2L)
    e10 <- 0L
    if (grepl("[eE]", text)) {
        e10 <- as.integer(sub("^[^eE]*[eE]", "", text))
        text <- sub("[eE].*$", "", text)
    }
    parts <- strsplit(text, ".", fixed = TRUE)[[1L]]
    fraction <- if (length(parts) > 1L) parts[[2L]] else ""
    digits <- as.integer(strsplit(paste0(parts[[1L]], fraction), "")[[1L]])
    K <- nchar(fraction) - e10
    value <- if (K <= 0L) {
        sum(digits * 10^(rev(seq_along(digits)) - 1L)) * 10^(-K)
    } else {
        divide <- function(d, q) {
            out <- numeric(length(d)); r <- 0
            for (i in seq_along(d)) { r <- r * 10 + d[[i]]; out[[i]] <- r %/% q; r <- r %% q }
            if (r != 0) return(NULL)
            keep <- which(out != 0)
            if (!length(keep)) 0 else out[keep[[1L]]:length(out)]
        }
        m <- digits
        left <- K
        while (!is.null(m) && left > 0L) {
            j <- min(left, 21L)
            m <- divide(m, 5^j)
            left <- left - j
        }
        if (is.null(m)) as.numeric(paste0(text, "e", e10))  # not dyadic: R's nearest
        else {
            mm <- sum(m * 10^(rev(seq_along(m)) - 1L))
            # Two steps keep 2^-K representable down to the subnormals.
            mm * 2^(-(K %/% 2L)) * 2^(-(K - K %/% 2L))
        }
    }
    if (negative) -value else value
}
.json_read <- function(text) {
    chars <- strsplit(text, "")[[1L]]
    n <- length(chars)
    i <- 1L
    skip <- function() while (i <= n && chars[[i]] %in% c(" ", "\n", "\t", "\r")) i <<- i + 1L
    value <- function() {
        skip()
        c <- chars[[i]]
        if (c == "{") {
            i <<- i + 1L
            out <- list()
            skip()
            if (chars[[i]] == "}") { i <<- i + 1L; return(structure(list(), names = character())) }
            repeat {
                skip()
                key <- value()
                skip()
                i <<- i + 1L  # ':'
                v <- value()
                out[key] <- list(v)
                skip()
                c <- chars[[i]]
                i <<- i + 1L
                if (c == "}") return(out)
            }
        }
        if (c == "[") {
            i <<- i + 1L
            out <- list()
            skip()
            if (chars[[i]] == "]") { i <<- i + 1L; return(out) }
            repeat {
                out[[length(out) + 1L]] <- list(value())
                skip()
                c <- chars[[i]]
                i <<- i + 1L
                if (c == "]") return(lapply(out, `[[`, 1L))
            }
        }
        if (c == "\"") {
            start <- i + 1L
            i <<- start
            buf <- character()
            while (chars[[i]] != "\"") {
                if (chars[[i]] == "\\") {
                    i <<- i + 1L
                    buf <- c(buf, switch(chars[[i]], n = "\n", t = "\t", r = "\r", b = "\b", f = "\f",
                                         u = { code <- strtoi(paste(chars[(i + 1L):(i + 4L)], collapse = ""), 16L)
                                               i <<- i + 4L; intToUtf8(code) },
                                         chars[[i]]))
                } else buf <- c(buf, chars[[i]])
                i <<- i + 1L
            }
            i <<- i + 1L
            return(paste(buf, collapse = ""))
        }
        if (substring(text, i, i + 3L) == "null") { i <<- i + 4L; return(NULL) }
        if (substring(text, i, i + 3L) == "true") { i <<- i + 4L; return(TRUE) }
        if (substring(text, i, i + 4L) == "false") { i <<- i + 5L; return(FALSE) }
        start <- i
        while (i <= n && chars[[i]] %in% c("-", "+", ".", "e", "E", as.character(0:9))) i <<- i + 1L
        .json_number(paste(chars[start:(i - 1L)], collapse = ""))
    }
    value()
}

.model_bytes <- function(text) .call("encode_bytes", charToRaw(enc2utf8(text)))
.model_text <- function(value) rawToChar(as.raw(.decode(value)))

.model_options <- c("weight", "penalty", "series", "rows", "residual_lag", "response_gram", "standardize",
                    "priority", "levels", "estimator", "variances", "clip")
.model_roles <- c(equality = 0L, index = 1L)

.model_equation <- function(name, formula, options) {
    spec <- list(name = name, formula = formula)
    for (key in names(options)) {
        if (!key %in% .model_options) stop("unknown equation option '", key, "'")
        value <- options[[key]]
        if (is.null(value)) next
        if (key == "series") value <- list(as.list(value[[1L]]), value[[2L]])
        if (key == "levels") value <- as.list(value)
        if (key == "clip") for (k in c("center", "scale")) if (!is.null(value[[k]])) value[[k]] <- as.list(value[[k]])
        if (key == "penalty" && is.list(value) && !is.null(value$adaptive))
            value$adaptive <- list(value$adaptive[[1L]], as.list(value$adaptive[[2L]]))
        if (key == "penalty" && is.list(value) && !is.null(value$elastic_net))
            value$elastic_net <- as.list(value$elastic_net)
        spec[[key]] <- value
    }
    spec
}

# A model: named formulas over named columns. `columns` maps each numeric
# column to its public absolute bound (NA for a declared factor); `keys` maps
# key columns to "equality" or "index"; `factors` maps factor columns to
# list(levels, reference, other); other arguments are equation options shared
# by every equation (an equation given as list(formula, options) overrides).
dp_model <- function(equations, columns, max_rows, keys = list(), factors = list(), fixed = FALSE,
                     nonnegative = character(), invariants = list(), ...) {
    if (is.character(equations) && length(equations) == 1L && is.null(names(equations)))
        equations <- list(y = equations)
    if (!length(equations) || is.null(names(equations))) stop("expected named equations")
    shared <- list(...)
    equations <- lapply(equations, function(value) {
        if (is.character(value)) list(formula = value, options = shared)
        else list(formula = value[[1L]], options = utils::modifyList(shared, value[[2L]]))
    })
    columns <- as.list(columns)
    for (name in names(columns)) if (is.na(columns[[name]]) && is.null(factors[[name]]))
        stop("a column with bound NA must be a declared factor")
    for (role in unlist(keys)) if (!role %in% names(.model_roles)) stop("key roles are 'equality' or 'index'")
    model <- structure(list(equations = equations, columns = columns, keys = keys, factors = factors,
                            max_rows = max_rows, fixed = fixed, nonnegative = nonnegative,
                            invariants = invariants, shared = shared, cache = new.env()),
                       class = "odp_model")
    bounds <- vapply(names(columns), function(name)
        if (is.na(columns[[name]])) length(factors[[name]]$levels) - 1 else as.numeric(columns[[name]]), 0)
    lanes <- lapply(invariants, function(inv) { inv$by <- .model_lanes(model, inv$by); inv })
    roles <- unname(.model_roles[unlist(keys)])
    model$space <- .moment_table_space(bounds, names(columns) %in% c(nonnegative, names(factors)), max_rows,
                                       fixed, if (is.null(roles)) integer() else roles, lanes)
    model
}

.model_lanes <- function(model, names) {
    lanes <- match(names, names(model$keys)) - 1L
    if (anyNA(lanes)) stop("unknown key column")
    as.numeric(lanes)
}

.model_specification <- function(model, equations = NULL) {
    if (is.null(equations)) equations <- model$equations
    else equations <- lapply(equations, function(value) {
        if (is.character(value)) list(formula = value, options = model$shared)
        else list(formula = value[[1L]], options = utils::modifyList(model$shared, value[[2L]]))
    })
    factors <- lapply(names(model$factors), function(name) {
        spec <- model$factors[[name]]
        levels <- spec$levels
        reference <- if (is.null(spec$reference)) levels[[1L]] else spec$reference
        other <- if (is.null(spec$other)) reference else spec$other
        list(column = name, levels = as.list(levels), reference = match(reference, levels) - 1L,
             other = match(other, levels) - 1L)
    })
    .json_write(list(fields = as.list(names(model$columns)), keys = as.list(names(model$keys)),
                     factors = factors,
                     equations = unname(Map(function(name, eq) .model_equation(name, eq$formula, eq$options),
                                            names(equations), equations))))
}

# Rows as a moment batch: numeric columns in order, factor labels as level
# indices (unknown labels as `other`), keys as signed words.
.model_pack <- function(model, data, fill = FALSE) {
    data <- as.data.frame(data, stringsAsFactors = FALSE)
    n <- nrow(data)
    values <- lapply(names(model$columns), function(name) {
        column <- data[[name]]
        # Prediction reads only the terms: other columns may be absent.
        if (is.null(column) && fill) column <- rep(0, n)
        if (is.null(column)) stop("missing column '", name, "'")
        if (is.na(model$columns[[name]])) {
            spec <- model$factors[[name]]
            levels <- spec$levels
            fallback <- if (!is.null(spec$other)) spec$other else if (!is.null(spec$reference)) spec$reference else levels[[1L]]
            labels <- as.character(column)
            labels[!labels %in% levels] <- fallback
            return(as.numeric(match(labels, levels) - 1L))
        }
        as.numeric(column)
    })
    numeric <- if (n) as.vector(t(do.call(cbind, values))) else numeric()
    pack <- function(words) .odp("pack_signed_words", if (!length(words)) integer() else words)
    keys <- lapply(names(model$keys), function(name) {
        if (is.null(data[[name]])) stop("missing key column '", name, "'")
        pack(as.numeric(data[[name]]))
    })
    roles <- unname(.model_roles[unlist(model$keys)])
    .moment_batch_value(n, rep(1L, length(model$columns)), if (is.null(roles)) integer() else roles,
                        numeric, do.call(c, c(list(raw()), keys)))
}

.model_bounds <- function(model, bounds) lapply(bounds, function(bound) {
    bound$by <- if (is.null(bound$by)) numeric() else .model_lanes(model, bound$by)
    bound
})

# The checked plan: the table to the released vector.
model_plan <- function(model) {
    if (is.null(model$cache$plan)) {
        spec <- .model_bytes(.model_specification(model))
        handle <- .odp("compile_model", model$space$handle, spec)
        if (is.null(handle)) {
            error <- .model_text(.call("model_error", model$space$handle, spec))
            stop("the model does not compile: ", error, call. = FALSE)
        }
        model$cache$plan <- .trans(handle)
    }
    model$cache$plan
}

# The plan's L2 sensitivity under contribution bounds: a list of
# list(by = key names, num_groups, per_group, exclusive).
model_map <- function(model, bounds) map(model_plan(model), .model_bounds(model, bounds))

# One Gaussian measurement of the plan at `scale`, returning a release.
model_measurement <- function(model, scale) {
    plan <- model_plan(model)
    handle <- .odp("make_model_measurement", plan$handle, .bits(as.numeric(scale)))
    if (is.null(handle)) stop("expected a finite nonnegative scale")
    force(scale)
    .measure(handle, finish = function(draw) model_release(model, draw, scale))
}

.model_invoke <- function(measurement, value)
    .finish(measurement$finish, .decode(.call("measure_invoke", measurement$handle, value)))

# Release once and fit every equation. Give `scale`, or `privacy_loss` (a
# budget from privacy_budget or loss_of) to calibrate the scale against the
# native privacy map under `bounds`.
model_fit <- function(model, data, bounds, scale = NULL, privacy_loss = NULL) {
    # The plan, its bounds and the calibration are public: settle them before
    # the private rows are read.
    if (is.null(scale) == is.null(privacy_loss)) stop("give exactly one of scale and privacy_loss")
    if (!is.null(scale)) return(release_fit(.model_invoke(model_measurement(model, scale), .model_pack(model, data))))
    distance <- .model_bounds(model, bounds)
    make <- function(s) model_measurement(model, s)
    measurement <- make(0)
    if (!check(measurement, distance, privacy_loss)) {
        if (all(privacy_loss$parameters == 0)) stop("the declared allowance cannot cover this measurement")
        measurement <- binary_search_chain(make, distance, privacy_loss)
    }
    if (!check(measurement, distance, privacy_loss)) stop("the measurement exceeds the privacy allowance")
    release_fit(.model_invoke(measurement, .model_pack(model, data)))
}

# A release from an external draw of this plan and its scale.
model_release <- function(model, draw, scale)
    structure(list(model = model, draw = as.numeric(draw), scale = as.numeric(scale)), class = "odp_model_release")

.release_args <- function(release)
    list(spec = .model_bytes(.model_specification(release$model)), draw = .fit_encode("f64Array", release$draw))

# States of the model's equations, or of other equations on the same columns
# (a refit; no privacy cost).
release_fit <- function(release, equations = NULL) {
    a <- .release_args(release)
    target <- .model_bytes(.model_specification(release$model, equations))
    handle <- .odp("fit_release", release$model$space$handle, a$spec, a$draw, .bits(release$scale), target)
    if (is.null(handle)) stop("the draw does not match the plan, or a specification is invalid")
    states <- .json_read(.model_text(handle))
    names(states) <- vapply(states, `[[`, "", "name")
    states <- lapply(states, .model_state)
    structure(states, release = release, equations = equations, class = "odp_model_fit")
}

.model_state <- function(s) {
    states <- if (!is.null(s$states)) s$states else if (!is.null(s$state)) list(s$state) else list()
    s$states <- lapply(states, function(st) list(rank = st$rank, intercept = unlist(st$intercept),
        coefficients = lapply(st$coefficients, unlist)))
    s$state <- NULL
    if (length(s$states)) {
        first <- s$states[[1L]]
        s$intercept <- first$intercept[[1L]]
        s$coefficients <- stats::setNames(first$coefficients[[1L]], unlist(s$terms))
        s$rank <- first$rank
    }
    for (key in c("mean", "variance", "scale", "variances")) if (!is.null(s[[key]])) s[[key]] <- unlist(s[[key]])
    if (!is.null(s$components)) s$components <- lapply(s$components, unlist)
    s$ok <- is.null(s$error)
    s
}

# A product of columns (one equation's sample and weight): value and noise variance.
release_read <- function(release, equation, ...) {
    a <- .release_args(release)
    request <- .model_bytes(.json_write(list(equation = equation, product = as.list(c(...)))))
    handle <- .odp("read_release", release$model$space$handle, a$spec, a$draw, .bits(release$scale), request)
    if (is.null(handle)) stop("the product is not in the release")
    out <- .json_read(.model_text(handle))
    c(value = out$value, variance = out$variance)
}

# Other equations on the same draw (no privacy cost).
fit_refit <- function(fit, equations) release_fit(attr(fit, "release"), equations)

# Predictions on public rows, lags read from earlier rows of the same series;
# NA where a row's window is incomplete.
.fit_state <- function(fit, equation, response) {
    model <- attr(fit, "release")$model
    s <- fit[[equation]]
    if (is.null(s) || !s$ok || !length(s$states)) stop("equation '", equation, "' has no fitted state")
    refit <- attr(fit, "equations")
    spec <- .json_read(.model_specification(model, if (equation %in% names(model$equations)) NULL else
        if (!is.null(refit[[equation]])) refit[equation] else stop("equation '", equation, "' is not in the model")))
    state <- list(specification = spec, equation = equation, intercept = s$states[[1L]]$intercept[[response]],
                  coefficients = as.list(s$states[[1L]]$coefficients[[response]]))
    .model_bytes(.json_write(state))
}

fit_predict <- function(fit, equation, data, response = 1L) {
    model <- attr(fit, "release")$model
    handle <- .odp("predict", model$space$handle, .fit_state(fit, equation, response), .model_pack(model, data, fill = TRUE))
    if (is.null(handle)) stop("rows do not match the table")
    out <- .decode(handle)
    out[is.nan(out)] <- NA
    out
}

# The verified rowwise prediction of one equation on the private table: a
# transformation to row data with the model's mapped fields and the prediction
# as its last field, clipped to a public bound. Lags are refused.
fit_inference <- function(fit, equation, response = 1L) {
    model <- attr(fit, "release")$model
    handle <- .odp("make_model_inference", model$space$handle, .fit_state(fit, equation, response))
    if (is.null(handle)) stop("equation '", equation, "' has no rowwise prediction (lags, or a state that does not match)")
    .trans(handle)
}

# A linear combination of one response's intercept ("1") and coefficients
# (by term name): value and noise standard error. Needs variances = TRUE.
fit_contrast <- function(fit, equation, weights, response = 1L) {
    s <- fit[[equation]]
    cov <- s$noise_covariance
    if (is.null(cov)) stop("equation '", equation, "' has no noise covariance: fit it with variances = TRUE")
    cov <- do.call(rbind, lapply(cov, unlist))
    st <- s$states[[1L]]
    r <- length(st$intercept)
    terms <- unlist(s$terms)
    p <- length(terms)
    c <- numeric(r + r * p)
    for (name in names(weights)) {
        if (name == "1") c[response] <- c[response] + weights[[name]]
        else {
            j <- r + (response - 1L) * p + match(name, terms)
            c[j] <- c[j] + weights[[name]]
        }
    }
    vector <- c(st$intercept, unlist(st$coefficients))
    c(value = sum(c * vector), se = sqrt(max(drop(t(c) %*% cov %*% c), 0)))
}

print.odp_model_fit <- function(x, ...) {
    for (name in names(x)) {
        s <- x[[name]]
        if (!s$ok) cat(name, ": error: ", s$error, "\n", sep = "")
        else if (!is.null(s$coefficients)) {
            cat(name, ": intercept ", format(s$intercept), "\n", sep = "")
            print(s$coefficients)
        } else cat(name, ": ", paste(setdiff(names(s), c("name", "ok")), collapse = ", "), "\n", sep = "")
    }
    invisible(x)
}
