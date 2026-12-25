# The usage guide's R blocks run in order in one session (MODEL_GUIDE.md), then
# the examples of the model help pages.
args <- commandArgs(trailingOnly = FALSE)
here <- dirname(normalizePath(sub("^--file=", "", args[grep("^--file=", args)])))
text <- paste(readLines(file.path(here, "..", "MODEL_GUIDE.md"), warn = FALSE), collapse = "\n")
starts <- gregexpr("```r\n", text, fixed = TRUE)[[1]]
checks <- 0L
session <- new.env()
for (s in starts) {
    rest <- substring(text, s + 5L)
    code <- substring(rest, 1L, regexpr("```", rest, fixed = TRUE) - 1L)
    capture.output(eval(parse(text = code), envir = session))
    checks <- checks + 1L
}
stopifnot(checks >= 1L)
for (page in Sys.glob(file.path(here, "..", "r", "man", "model*.Rd"))) {
    ex <- tempfile(fileext = ".R")
    tools::Rd2ex(page, ex)
    if (file.exists(ex)) {
        capture.output(source(ex, local = new.env()))
        checks <- checks + 1L
    }
}
cat(sprintf("R guide: %d blocks and help-page examples ran\n", checks))
