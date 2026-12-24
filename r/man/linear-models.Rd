\name{unit_of}
\alias{unit_of}
\alias{loss_of}
\title{Privacy units and privacy losses}
\description{
Declare the privacy unit and allowance used by \code{Context$compositor}.
Models, their moment table spaces and their contribution bounds are declared
with \code{dp_model}.
}
\usage{
unit_of(contributions = NULL, changes = NULL, absolute = NULL, l1 = NULL,
        l2 = NULL, local = NULL, identifier = NULL, ordered = FALSE, U = NULL)
loss_of(epsilon = NULL, delta = NULL, rho = NULL)
}
\arguments{
  \item{contributions, changes}{Number of insertions or removals, or number of
    replacements. One replacement counts as two symmetric edits.}
  \item{absolute, l1, l2, local}{Numeric aggregate or local privacy distance.}
  \item{identifier, ordered}{Not currently supported.}
  \item{U}{Optional numeric distance type.}
  \item{epsilon, delta, rho}{Privacy parameters. Supply either epsilon or rho.
    A missing delta denotes zero.}
}
\value{
A list with \code{metric} and \code{distance}, or a privacy budget.
}
