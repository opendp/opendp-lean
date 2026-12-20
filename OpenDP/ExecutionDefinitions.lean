module

public import OpenDP.Samplers.Definitions
public import OpenDP.Samplers.Entropy
public import OpenDP.Samplers.EntropyLawDefinitions
public import OpenDP.Dynamic.Definitions
public import OpenDP.Dynamic.StateDefinitions
public import OpenDP.Dynamic.ObservationDefinitions
public import OpenDP.Dynamic.ContextualMeasure
public import OpenDP.Dynamic.ContextualFilter
public import OpenDP.Dynamic.ContextualTranscript
public import OpenDP.Dynamic.ContextualRegistry
public import OpenDP.Dynamic.TerminalOutcome
public import OpenDP.Dynamic.SerialDefinitions
public import OpenDP.Dynamic.OwnershipDefinitions

/-! Execution correspondence review entry point. See EXECUTION_DEFINITIONS.md.

The imported definitions state the finite-tape interpretation, primitive runtime
contracts, certification obligations and native observations. The contextual
transcript theorems use the live release law at the exported queryable boundary.
All runtime claims retain their primitive coupling premises.
The observation definitions intentionally refer to actual native entry points,
not a duplicate interpreter, so their imports include executable code.
-/
