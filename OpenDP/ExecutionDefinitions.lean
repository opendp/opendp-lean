module

public import OpenDP.Samplers.Definitions
public import OpenDP.Samplers.Entropy
public import OpenDP.Samplers.EntropyLawDefinitions
public import OpenDP.Dynamic.Definitions
public import OpenDP.Dynamic.StateDefinitions
public import OpenDP.Dynamic.ObservationDefinitions
public import OpenDP.Dynamic.SerialDefinitions
public import OpenDP.Dynamic.OwnershipDefinitions

/-! Execution correspondence review entry point. See EXECUTION_DEFINITIONS.md.

The imported definitions state the finite-tape interpretation, primitive runtime
contracts, certification obligations and native observations. Importing them does
not assert that the external runtime satisfies the contracts. Proofs remain in
Samplers, Dynamic.Core, Dynamic.EntropyLaw and the transcript refinement modules.
The observation definitions intentionally refer to actual native entry points,
not a duplicate interpreter, so their imports include executable code.
-/
