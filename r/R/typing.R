# The existing OpenDP R names can denote the same simple native type strings.
i8 <- "i8"
i16 <- "i16"
i32 <- "i32"
i64 <- "i64"
u8 <- "u8"
u16 <- "u16"
u32 <- "u32"
u64 <- "u64"
f32 <- "f32"
f64 <- "f64"
bool <- "bool"

# Infer only from public, unclassed scalar/vector examples. Strings are
# deliberately not inferred as integers: a wide integer requires an explicit dtype.
infer_atom_type <- function(public_example) {
    if (is.object(public_example) || !length(public_example) || anyNA(public_example))
        stop("expected a non-missing, unclassed public example", call. = FALSE)
    switch(typeof(public_example),
           integer = "i32", double = "f64", logical = "bool",
           stop("unsupported public example type", call. = FALSE))
}

ExtrinsicObject <- "ExtrinsicObject"

UserQueryable <- "UserQueryable"
