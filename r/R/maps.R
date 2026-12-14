# Native map interchange continues to use lossless key/value pairs.
# Accept R's standard hash table as an additional input representation.
new_hashtab <- function(keys, vals) {
    if (length(keys) != length(vals))
        stop("keys and vals must have the same length", call. = FALSE)
    result <- utils::hashtab()
    for (i in seq_along(keys))
        utils::sethash(result, keys[[i]], vals[[i]])
    result
}

.map_pairs <- function(x) {
    if (utils::is.hashtab(x)) {
        pairs <- vector("list", utils::numhash(x))
        i <- 0L
        utils::maphash(x, function(key, value) {
            i <<- i + 1L
            pairs[[i]] <<- list(key, value)
        })
        return(pairs)
    }
    if (!is.list(x) || !all(vapply(x, function(pair) length(pair) == 2L, logical(1))))
        stop("expected a hash table or list of key/value pairs", call. = FALSE)
    x
}

as_hashtab <- function(x) {
    if (utils::is.hashtab(x)) return(x)
    pairs <- .map_pairs(x)
    new_hashtab(lapply(pairs, "[[", 1L), lapply(pairs, "[[", 2L))
}
