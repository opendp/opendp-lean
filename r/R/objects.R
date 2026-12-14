# Callable objects follow the existing OpenDP R interface. The native
# handle and optional host postprocessing remain the single source of state.
.callable <- function(h, kind, finish = NULL, space = NULL) {
    force(h)
    force(kind)
    force(finish)
    force(space)
    x <- function(attr, arg, d_in, d_out, query) {
        supplied <- c(!missing(attr), !missing(arg), !missing(d_in), !missing(query))
        if (sum(supplied) != 1L || (!missing(d_out) && missing(d_in)))
            stop("expected one of attr, arg, d_in or query", call. = FALSE)
        if (!missing(query)) {
            if (!kind %in% c("odp_queryable", "odp_user_queryable")) stop("expected a queryable", call. = FALSE)
            return(opendplean::query(x, query))
        }
        if (!missing(arg)) {
            if (kind %in% c("odp_queryable", "odp_user_queryable")) stop("use query= for a queryable", call. = FALSE)
            return(invoke(x, arg))
        }
        if (!missing(d_in)) {
            if (kind == "odp_queryable" && missing(d_out)) return(privacy_loss(x, d_in))
            if (!kind %in% c("odp_transformation", "odp_measurement"))
                stop("expected a transformation or measurement", call. = FALSE)
            if (missing(d_out)) return(map(x, d_in))
            return(check(x, d_in, d_out))
        }
        switch(attr,
            input_space = input_space(x),
            input_domain = input_domain(x),
            input_metric = input_metric(x),
            output_space = output_space(x),
            output_domain = output_domain(x),
            output_metric = output_metric(x),
            ptr = h,
            stop("unrecognized attribute: ", attr, call. = FALSE))
    }
    x <- structure(x, class = c(kind, "odp_callable", "function"),
                   handle = h, finish = finish, space = space)
    x
}

# Keep internal field access consistent with other native descriptors.
`$.odp_callable` <- function(x, name) attr(x, name, exact = TRUE)

print.odp_callable <- function(x, ...) {
    cat(switch(class(x)[1L], odp_transformation = "Transformation",
               odp_measurement = "Measurement", odp_odometer = "Odometer",
               odp_queryable = "Queryable", odp_user_queryable = "UserQueryable"))
    if (!inherits(x, c("odp_queryable", "odp_user_queryable"))) {
        cat(" (", domain_carrier_type(input_domain(x)), ", ",
            metric_type(input_metric(x)), ")", sep = "")
        if (inherits(x, "odp_transformation"))
            cat(" -> (", domain_carrier_type(output_domain(x)), ", ",
                metric_type(output_metric(x)), ")", sep = "")
    }
    cat("\n")
    invisible(x)
}

domain_carrier_type <- function(domain) {
    d <- .h(domain, "odp_domain")
    tag <- names(odp_tags)[match(.tag("domain_carrier_tag", d), odp_tags)]
    if (identical(tag, "map")) {
        key <- domain_carrier_type(.domain(.call("domain_map_key", d)))
        value <- domain_carrier_type(.domain(.call("domain_map_value", d)))
        return(paste0("Map<", key, ", ", value, ">"))
    }
    if (tag %in% c("nat", "int", "natList", "intList")) {
        signed <- tag %in% c("int", "intList")
        width <- .status("domain_integer_width", d)
        atom <- if (width == 0) "Nat" else paste0(if (signed) "i" else "u", width)
        return(if (tag %in% c("natList", "intList")) paste0("Vec<", atom, ">") else atom)
    }
    switch(tag, host = "ExtrinsicObject", bool = "bool", float = "f64", float32 = "f32",
           f64Array = "Vec<f64>", f32List = "Vec<f32>",
           stop("unsupported domain carrier", call. = FALSE))
}
domain_nan <- function(domain) as.logical(.status("domain_nan", .h(domain, "odp_domain")))
metric_type <- function(metric) {
    if (!inherits(metric, "odp_metric")) stop("expected metric", call. = FALSE)
    if (inherits(metric, "odp_user_metric")) return("ExtrinsicDistance")
    names(odp_metrics)[match(unclass(metric), odp_metrics)]
}
print.odp_domain <- function(x, ...) {
    cat("Domain<", domain_carrier_type(x), ">\n", sep = "")
    invisible(x)
}
print.odp_metric <- function(x, ...) {
    cat("Metric<", metric_type(x), ">\n", sep = "")
    invisible(x)
}

# As in OpenDP R, turn a constructor into a function that accepts the
# preceding space or transformation as the first argument of an R pipe.
to_then <- function(constructor) {
    if (!is.function(constructor) ||
        !identical(utils::head(names(formals(constructor)), 2L), c("input_domain", "input_metric")))
        stop("constructor must start with input_domain and input_metric", call. = FALSE)
    force(constructor)
    function(lhs, ...) {
        build <- function(space, ...) constructor(space_domain(space), space_metric(space), ...)
        chain(lhs, .partial(build, ...))
    }
}
then_postprocess <- function(lhs, f) postprocess(lhs, f)
