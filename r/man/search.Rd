\name{binary_search}
\alias{binary_search}
\alias{binary_search_param}
\alias{binary_search_chain}
\alias{exponential_bounds_search}
\title{Search public parameters against a monotone relation}
\description{Find the closest passing parameter without invoking a measurement or accessing private data.}
\usage{
binary_search(predicate, bounds = NULL, .T = NULL, return_sign = FALSE)
binary_search_param(make_chain, d_in, d_out, bounds = NULL, .T = NULL)
binary_search_chain(make_chain, d_in, d_out, bounds = NULL, .T = NULL)
exponential_bounds_search(predicate, .T = NULL)
}
\arguments{
\item{predicate}{Deterministic public function returning one non-missing Boolean. It must be monotone on the contiguous evaluable interval.}
\item{bounds}{Two public endpoints, either of which can be \code{NULL} for exponential inference.}
\item{.T}{Search type, \code{"float"} or \code{"int"}; inferred if omitted.}
\item{return_sign}{Also return the direction from the boundary toward passing values.}
\item{make_chain}{Public constructor taking one numeric parameter and returning a transformation or measurement.}
\item{d_in}{Input distance for the public relation check.}
\item{d_out}{Output distance or privacy budget for the public relation check.}
}
\details{The closest representable passing point is returned. Inferred bounds expand exponentially. When a native \code{Overflow} makes an endpoint unavailable, the search attempts to recover the decision boundary inside the evaluable range. Search functions do not make a data-dependent privacy release.}
\value{A parameter; when \code{return_sign} is true, a pair containing the parameter and direction. \code{binary_search_chain} returns the constructed computation. \code{exponential_bounds_search} returns two bracketing endpoints, or \code{NULL} if none are found.}
\examples{
binary_search(function(x) x >= 5, bounds = c(0L, 10L))
binary_search(function(x) x <= 5, bounds = list(0L, NULL))
}
