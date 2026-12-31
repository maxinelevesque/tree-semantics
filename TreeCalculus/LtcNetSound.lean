/-
# Generic regions and strict LTC compilation soundness

The imported modules prove signature-generic constructor regions, framing,
boundary returns, exact copy/erase, and compositional circuit execution.
F2's predicates and full resource contracts are instances; the existing LTC
table satisfies the same decidable resource shape in its own enumeration.
Every raw compiled LTC term is well-formed. All nine contextual dispatches
compose through `StrictCharges.plan_exact`: every `StrictEval` compiles with
exact interaction count `size t - 1 + surcharge + copied + dropped`, correct
readback, no garbage, and termination in every interaction order.
The producer-node, agent and loop ledgers are derived for every actual W1
run; `AccountedStep.of_fireChecked` derives F5's old balance fields.
The compiled-run size law has uniform burn three per application/fork event;
the signed source/net volume difference is exactly three times the difference
between net and source contraction counts.

LTC is Zya's design [disp], `docs/interaction-nets/disp-ic.md` §3.1.
The implementation and generic net proofs are independent of disp's code.

Not proved here. The net contraction count is not identified with the strict
source count, nor are the individual net pulses identified with source
copied/dropped volumes. These missing labelled identifications are not implied
by equality of finishing lengths. No adequacy, unrestricted normalization or
lazy soundness theorem is asserted.
-/
import TreeCalculus.IxRegionTree
import TreeCalculus.LtcNetSoundICompile
import TreeCalculus.LtcNetSoundAccount
import TreeCalculus.LtcNetSoundApply
import TreeCalculus.LtcNetSoundBalance
import TreeCalculus.LtcNetSoundExamples
