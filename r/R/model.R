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

.model_roles <- c(equality = 0L, index = 1L)

.model_equation <- function(name, formula, options) {
    spec <- list(name = name, formula = formula)
    for (key in names(options)) {
        value <- options[[key]]
        if (is.null(value)) next
        # (the native reader takes a bare value where it expects a list)
        if (key == "series") value <- list(value[[1L]], value[[2L]])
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
    # Numeric columns are clamped to their bounds; prediction rows are packed as given.
    .pack_table(model$space$handle, numeric, n, do.call(c, c(list(raw()), keys)), clamp = !fill)
}

.model_bounds <- function(model, bounds) lapply(bounds, function(bound) {
    bound$by <- if (is.null(bound$by)) numeric() else .model_lanes(model, bound$by)
    bound
})

# Why a specification does not compile on the model's table, or "".
.model_error <- function(model, spec) {
    error <- .model_text(.call("model_error", model$space$handle, spec))
    if (nzchar(error)) paste0("the model does not compile: ", error) else ""
}

.model_stop <- function(model, spec, otherwise) {
    error <- .model_error(model, spec)
    stop(if (nzchar(error)) error else otherwise, call. = FALSE)
}

# The checked plan: the table to the released vector.
model_plan <- function(model) {
    if (is.null(model$cache$plan)) {
        spec <- .model_bytes(.model_specification(model))
        handle <- .odp("compile_model", model$space$handle, spec)
        if (is.null(handle)) .model_stop(model, spec, "the model does not compile")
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

# The noise to expect before fitting, from public information only. Give
# `scale`, or `privacy_loss` and `bounds` to calibrate it as model_fit does.
# Returns list(scale, statistics): for each equation, a named vector of the
# exact noise standard deviation of each statistic it reads (independent of the
# data). With public or made-up `data`, also `coefficients`: each equation's
# coefficient noise standard deviations if the private data had these rows'
# statistics (approximate: a coefficient's noise depends on the data).
model_preview <- function(model, bounds = NULL, scale = NULL, privacy_loss = NULL, data = NULL) {
    if (is.null(scale) == is.null(privacy_loss)) stop("give exactly one of scale and privacy_loss")
    if (is.null(scale)) {
        if (is.null(bounds)) stop("calibrating a scale needs contribution bounds")
        distance <- .model_bounds(model, bounds)
        make <- function(s) structure(model_measurement(model, s), odp_scale = s)
        measurement <- make(0)
        if (!check(measurement, distance, privacy_loss)) {
            if (all(privacy_loss$parameters == 0)) stop("the declared allowance cannot cover this measurement")
            measurement <- binary_search_chain(make, distance, privacy_loss)
        }
        scale <- attr(measurement, "odp_scale")
    }
    spec <- .model_bytes(.model_specification(model))
    handle <- .odp("model_preview", model$space$handle, spec, .bits(as.numeric(scale)))
    if (is.null(handle)) .model_stop(model, spec, "the model does not compile, or the scale is invalid")
    equations <- .json_read(.model_text(handle))
    statistics <- lapply(equations, function(e) {
        sd <- vapply(e$statistics, function(x) if (is.null(x$sd)) NA_real_ else as.numeric(x$sd), 0)
        names(sd) <- vapply(e$statistics, `[[`, "", "statistic")
        sd
    })
    names(statistics) <- vapply(equations, `[[`, "", "name")
    out <- list(scale = as.numeric(scale), statistics = statistics)
    if (!is.null(data)) {
        ns_plan <- model_plan(model)
        draw <- .decode(.call("dyn_invoke", ns_plan$handle, .model_pack(model, data)))
        refit <- lapply(model$equations, function(e) list(e$formula, utils::modifyList(e$options, list(variances = TRUE))))
        fit <- release_fit(model_release(model, draw, scale), refit)
        out$coefficients <- lapply(fit, function(s) {
            if (!isTRUE(s$ok) || is.null(s$variances)) return(NULL)
            v <- unlist(s$variances)
            labels <- c("intercept", unlist(s$terms))
            n <- min(length(v), length(labels))
            stats::setNames(sqrt(pmax(v[seq_len(n)], 0)), labels[seq_len(n)])
        })
    }
    out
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
    if (is.null(handle)) .model_stop(release$model, target, "the draw does not match the plan, or a specification is invalid")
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
    # every output as a vector or matrix, except the structured ones
    for (key in setdiff(names(s), c("name", "error", "terms", "states", "status", "diagnostics", "levels",
                                    "covariance", "coefficients", "intercept", "rank")))
        if (!is.null(s[[key]])) s[[key]] <- .model_shape(s[[key]])
    # an estimator of several outputs or classes: a matrix of coefficients
    # (one row per output or class) and an intercept per row
    if (!length(s$states)) for (key in c("coefficients", "intercept", "covariance"))
        if (!is.null(s[[key]])) s[[key]] <- .model_shape(s[[key]])
    s$ok <- is.null(s$error)
    s
}

# A product of columns (one equation's sample and weight): value and noise variance.
release_read <- function(release, equation, ..., by = NULL, left = NULL, right = NULL) {
    out <- .release_read(release, list(equation = equation, product = .statistic(c(...), by, left, right)))
    c(value = out$value, variance = out$variance)
}

# Several statistics of one equation: values and noise covariance matrix.
# Each statistic is a character vector of column names, or a list with `by`,
# `left` and `right` (a per-group product, as a within fit reads it).
release_read_joint <- function(release, equation, statistics) {
    products <- lapply(statistics, function(s)
        if (is.list(s)) .statistic(NULL, s$by, s$left, s$right) else .statistic(s, NULL, NULL, NULL))
    out <- .release_read(release, list(equation = equation, products = products))
    list(values = unlist(out$values), covariance = do.call(rbind, lapply(out$covariance, unlist)))
}

.statistic <- function(product, by, left, right) {
    if (is.null(by)) return(as.list(product))
    if (length(product)) stop("a per-group read takes `left` and `right`, not a product")
    list(by = as.list(by), left = as.list(left), right = as.list(right))
}

.release_read <- function(release, request) {
    a <- .release_args(release)
    handle <- .odp("read_release", release$model$space$handle, a$spec, a$draw, .bits(release$scale),
                   .model_bytes(.json_write(request)))
    if (is.null(handle)) stop("the statistic is not in the release")
    .json_read(.model_text(handle))
}

# Other equations on the same draw (no privacy cost).
fit_refit <- function(fit, equations) release_fit(attr(fit, "release"), equations)

# Predictions on public rows, lags read from earlier rows of the same series;
# NA where a row's window is incomplete.
# JSON arrays as R values: numbers or strings as a vector, rows of numbers as
# a matrix (one row per entry), a list of such matrices as a list.
.model_shape <- function(x) {
    if (!is.list(x) || !length(x)) return(x)
    if (all(vapply(x, function(v) !is.list(v) && length(v) == 1L, logical(1)))) return(unlist(x))
    if (all(vapply(x, function(v) is.list(v) && all(vapply(v, function(u) !is.list(u), logical(1))), logical(1))))
        return(do.call(rbind, lapply(x, function(v) as.numeric(unlist(v)))))
    lapply(x, .model_shape)
}

.fit_state <- function(fit, equation, response, ..., intercept = NULL, coefficients = NULL) {
    model <- attr(fit, "release")$model
    s <- fit[[equation]]
    if (is.null(s) || !s$ok || !length(s$states)) stop("equation '", equation, "' has no fitted state")
    refit <- attr(fit, "equations")
    spec <- .json_read(.model_specification(model, if (equation %in% names(model$equations)) NULL else
        if (!is.null(refit[[equation]])) refit[equation] else stop("equation '", equation, "' is not in the model")))
    if (is.null(intercept)) intercept <- s$states[[1L]]$intercept[[response]]
    if (is.null(coefficients)) coefficients <- s$states[[1L]]$coefficients[[response]]
    state <- list(specification = spec, equation = equation, intercept = intercept,
                  coefficients = as.list(coefficients), ...)
    .model_bytes(.json_write(state))
}

# `forecast` lists rows (1-based) whose response is unknown: each takes its
# own prediction as the response, so later rows' lags read it (a recursive
# multi-step forecast of the first response).
fit_predict <- function(fit, equation, data, response = 1L, forecast = integer()) {
    model <- attr(fit, "release")$model
    state <- .fit_state(fit, equation, response, forecast = as.list(as.integer(forecast) - 1L))
    handle <- .odp("predict", model$space$handle, state, .model_pack(model, data, fill = TRUE))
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

# The coefficient covariance in state order: "noise" (needs variances = TRUE),
# "sampling" or "total" (sampling plus noise; needs standard_errors = TRUE).
.fit_covariance <- function(fit, equation, covariance) {
    s <- fit[[equation]]
    noise <- s$noise_covariance
    sampling <- s$sampling_covariance
    if (identical(covariance, "noise")) {
        if (is.null(noise)) stop("equation '", equation, "' has no noise covariance: fit it with variances = TRUE")
        return(noise)
    }
    if (!covariance %in% c("sampling", "total")) stop("covariance is 'noise', 'sampling' or 'total'")
    if (is.null(sampling) || is.null(noise))
        stop("equation '", equation, "' has no sampling covariance: fit it with standard_errors = TRUE ",
             "(least squares without blocks, instruments, offset, penalty, measurement error or sigma)")
    if (identical(covariance, "sampling")) sampling else sampling + noise
}

# A linear combination of one response's intercept ("1") and coefficients (by
# term name), as a vector in state order.
.fit_weights <- function(fit, equation, weights, response) {
    s <- fit[[equation]]
    st <- s$states[[1L]]
    r <- length(st$intercept)
    terms <- unlist(s$terms)
    p <- length(terms)
    c <- numeric(r + r * p)
    for (name in names(weights)) {
        if (name == "1") c[response] <- c[response] + weights[[name]]
        else {
            k <- match(name, terms)
            if (is.na(k)) stop("'", name, "' is not a term of equation '", equation, "'")
            j <- r + (response - 1L) * p + k
            c[j] <- c[j] + weights[[name]]
        }
    }
    c
}

.fit_vector <- function(fit, equation) {
    st <- fit[[equation]]$states[[1L]]
    c(st$intercept, unlist(st$coefficients))
}

# A linear combination of one response's intercept ("1") and coefficients
# (by term name): value and standard error under the chosen covariance.
fit_contrast <- function(fit, equation, weights, response = 1L, covariance = "noise") {
    cov <- .fit_covariance(fit, equation, covariance)
    c <- .fit_weights(fit, equation, weights, response)
    c(value = sum(c * .fit_vector(fit, equation)), se = sqrt(max(drop(t(c) %*% cov %*% c), 0)))
}

# The Wald test of linear hypotheses on one response, jointly: each hypothesis
# is a named vector of weights (its combination is 0), or a list(weights, value).
fit_wald <- function(fit, equation, hypotheses, response = 1L, covariance = "total") {
    cov <- .fit_covariance(fit, equation, covariance)
    parts <- lapply(hypotheses, function(h) if (is.list(h)) h else list(h, 0))
    L <- do.call(rbind, lapply(parts, function(h) .fit_weights(fit, equation, h[[1L]], response)))
    estimates <- drop(L %*% .fit_vector(fit, equation))
    d <- estimates - vapply(parts, function(h) as.numeric(h[[2L]]), numeric(1))
    V <- L %*% cov %*% t(L)
    e <- eigen(V, symmetric = TRUE)
    keep <- e$values > max(e$values) * nrow(V) * .Machine$double.eps
    inverse <- e$vectors[, keep, drop = FALSE] %*% (t(e$vectors[, keep, drop = FALSE]) / e$values[keep])
    statistic <- drop(t(d) %*% inverse %*% d)
    df <- sum(keep)
    list(statistic = statistic, df = df, p_value = pchisq(statistic, df, lower.tail = FALSE), estimates = estimates)
}

# Predictions of one response at public rows with standard errors under the
# chosen covariance. The design at each row is the model's own (factors,
# products, lags, clips), read from predictions with unit states.
fit_effects <- function(fit, equation, data, response = 1L, covariance = "total") {
    cov <- .fit_covariance(fit, equation, covariance)
    model <- attr(fit, "release")$model
    s <- fit[[equation]]
    st <- s$states[[1L]]
    r <- length(st$intercept)
    p <- length(unlist(s$terms))
    packed <- .model_pack(model, data, fill = TRUE)
    column <- function(intercept, coefficients) {
        handle <- .odp("predict", model$space$handle,
                       .fit_state(fit, equation, response, intercept = intercept, coefficients = coefficients), packed)
        if (is.null(handle)) stop("rows do not match the table")
        .decode(handle)
    }
    # predict may add an affine part (an offset): read it with the zero state
    base <- column(0, numeric(p))
    X <- cbind(column(1, numeric(p)), vapply(seq_len(p), function(j) column(0, as.numeric(seq_len(p) == j)),
                                              numeric(length(base)))) - base
    index <- c(response, r + (response - 1L) * p + seq_len(p))
    C <- cov[index, index, drop = FALSE]
    beta <- c(st$intercept[[response]], unlist(st$coefficients[[response]]))
    data.frame(prediction = base + drop(X %*% beta), se = sqrt(pmax(rowSums((X %*% C) * X), 0)))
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
