/-
# Exact success grammar for the elementary source reader

The completion relation is a specification of prefix constructor syntax and
pending constructor contexts. It is proved backward through EACH actual
machine transition. Consequently every done Tree has exactly the original
input tokens, with no silently ignored suffix or uncharged source node.

Not proved here: external byte/token layout, arbitrary evaluator failure
classification or host runtime.
-/
import TreeCalculus.ReflHeapPushSourceTotal

namespace TreeCalculus
namespace Tree

inductive rhpSourceCompletion : rhpSourceCfg → Tree → Prop where
  | done (t : Tree) : rhpSourceCompletion (.done t) t
  | finish (t : Tree) : rhpSourceCompletion (.returning t [] []) t
  | read {xs tail : List rhpSourceToken} {k : rhpSourceStack} {t whole : Tree} :
      xs = rhpSourceWire t ++ tail → rhpSourceCompletion (.returning t tail k) whole →
        rhpSourceCompletion (.read xs k) whole
  | stem {t whole : Tree} {rest : List rhpSourceToken} {k : rhpSourceStack} :
      rhpSourceCompletion (.returning (.stem t) rest k) whole →
        rhpSourceCompletion (.returning t rest (.stem :: k)) whole
  | left {t u whole : Tree} {xs tail : List rhpSourceToken} {k : rhpSourceStack} :
      xs = rhpSourceWire u ++ tail → rhpSourceCompletion (.returning (.fork t u) tail k) whole →
        rhpSourceCompletion (.returning t xs (.left :: k)) whole
  | right {t u whole : Tree} {rest : List rhpSourceToken} {k : rhpSourceStack} :
      rhpSourceCompletion (.returning (.fork t u) rest k) whole →
        rhpSourceCompletion (.returning u rest (.right t :: k)) whole

theorem rhpSourceStep_completion {c d : rhpSourceCfg} {a : Nat} {whole : Tree}
    (hs : rhpSourceStep c a d) (hd : rhpSourceCompletion d whole) : rhpSourceCompletion c whole := by
  cases c with
  | read xs k =>
    cases xs with
    | nil => cases hs; cases hd
    | cons x xs =>
      cases x with
      | leaf => cases hs; exact .read rfl hd
      | stem =>
        cases hs
        cases hd with
        | read hw hret =>
          cases hret with
          | stem hjoined =>
            exact .read (by rw [hw]; rfl) hjoined
      | fork =>
        cases hs
        cases hd with
        | read hw hret =>
          cases hret with
          | left hu hjoined =>
            exact .read (by rw [hw, hu]; simp only [rhpSourceWire, List.cons_append, List.append_assoc]) hjoined
  | returning t xs k =>
    cases k with
    | nil =>
      cases xs with
      | nil => cases hs; cases hd; exact .finish _
      | cons x xs => cases hs; cases hd
    | cons frame k =>
      cases frame with
      | stem => cases hs; exact .stem hd
      | left =>
        cases hs
        cases hd with
        | read hw hret =>
          cases hret with
          | right hjoined => exact .left hw hjoined
      | right u => cases hs; exact .right hd
  | done t => simp [rhpSourceStep, rhpSourceNext] at hs
  | failed rest => simp [rhpSourceStep, rhpSourceNext] at hs

theorem rhpSourceExec_completion {c d : rhpSourceCfg} {steps allocated : Nat} {whole : Tree}
    (h : rhpSourceExec c steps allocated d) :
    rhpSourceCompletion d whole → rhpSourceCompletion c whole := by
  induction h with
  | refl => exact id
  | cons hs ht ih => intro hd; exact rhpSourceStep_completion hs (ih hd)

/-- This is the converse of concrete constructor-by-constructor decoding,
proved from the actual execution rather than added as a result field. -/
theorem rhpSource_success_inverse {xs : List rhpSourceToken} {t : Tree} {steps allocated : Nat}
    (h : rhpSourceExec (.read xs []) steps allocated (.done t)) : xs = rhpSourceWire t := by
  have hc := rhpSourceExec_completion h (.done t)
  cases hc with
  | read hw hret =>
    cases hret with
    | finish t => simpa only [List.append_nil] using hw

theorem rhpSource_success_size {xs : List rhpSourceToken} {t : Tree} {steps allocated : Nat}
    (h : rhpSourceExec (.read xs []) steps allocated (.done t)) : t.size = xs.length := by
  rw [rhpSource_success_inverse h, rhpSourceWire_length]

end Tree
end TreeCalculus
