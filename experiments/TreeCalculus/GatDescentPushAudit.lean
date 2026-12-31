/-
N3 audit (non-root, not imported by `TreeCalculus.lean`): elaborated
signatures and axiom footprint of every declaration of the three modules
compiled under Lean's default `autoImplicit`:
`GatDescentPushSameFamily`, `GatDescentPushUniversal`, `GatDescentPushPres`.

This diagnostic exposes inferred parameters and assumptions for inspection.

* Every non-internal constant of the three modules is enumerated from the
  imported module data (not from a hand list). For each: its kind, universe
  parameters, full elaborated type with `pp.explicit`, the complete binder
  telescope (name, elaborated type, binder kind: explicit / implicit /
  strict-implicit / instance) and its axiom set (`Lean.collectAxioms`, the
  function behind `#print axioms`). An auto-bound name would appear as an
  extra implicit binder carrying the misspelled identifier.
* A static inventory of the 120 intended top-level declarations (24 + 43 +
  53, from the source) is compared with the enumerated top-level names;
  missing names fail the audit, extra names are reported.
* The union of axioms over all audited constants is reported.

This file proves nothing new and adds no declarations to the library.
Run this diagnostic separately from the library.
-/
import TreeCalculus.GatDescentPushSameFamily
import TreeCalculus.GatDescentPushUniversal
import TreeCalculus.GatDescentPushPres
import Lean

set_option autoImplicit false

open Lean Meta Elab Command

namespace TreeCalculus.Gat.N3Audit

def auditModules : List Name :=
  [`TreeCalculus.GatDescentPushSameFamily, `TreeCalculus.GatDescentPushUniversal,
    `TreeCalculus.GatDescentPushPres]

/-- The intended top-level declarations, from the source (24 + 43 + 53). -/
def auditExpected : List Name := [
    `TreeCalculus.Gat.n3pC, `TreeCalculus.Gat.n3pLaws, `TreeCalculus.Gat.n3pLaws_nonempty,
    `TreeCalculus.Gat.n3pJunk, `TreeCalculus.Gat.n3pSelect_laws, `TreeCalculus.Gat.n3pGlobal,
    `TreeCalculus.Gat.n3pChart, `TreeCalculus.Gat.n3pFamily_effective, `TreeCalculus.Gat.n3pGlobal_ops,
    `TreeCalculus.Gat.n3pChart_nonidentity, `TreeCalculus.Gat.n3pChart_typed_values, `TreeCalculus.Gat.n3pChart_raw_disagree,
    `TreeCalculus.Gat.n3pGlobal_satisfies, `TreeCalculus.Gat.n3pChart_satisfies, `TreeCalculus.Gat.n3pGlobal_law_value,
    `TreeCalculus.Gat.n3pCovered, `TreeCalculus.Gat.n3pGood_covered, `TreeCalculus.Gat.n3pBad_transition_hom,
    `TreeCalculus.Gat.n3pOption_left_inv, `TreeCalculus.Gat.n3pOption_right_inv, `TreeCalculus.Gat.n3pBad_noRealization,
    `TreeCalculus.Gat.n3pCollapsed, `TreeCalculus.Gat.n3pCollapsed_commutes, `TreeCalculus.Gat.n3pCollapsed_uncovered,
    `TreeCalculus.Gat.n3pWord, `TreeCalculus.Gat.n3pOpDecl, `TreeCalculus.Gat.n3pAx,
    `TreeCalculus.Gat.n3pPres, `TreeCalculus.Gat.n3pWord_three, `TreeCalculus.Gat.n3pPres_three,
    `TreeCalculus.Gat.n3pPres_sort, `TreeCalculus.Gat.n3pPres_op, `TreeCalculus.Gat.n3pPres_ax,
    `TreeCalculus.Gat.n3pPres_lookup, `TreeCalculus.Gat.n3pWord_derivable, `TreeCalculus.Gat.n3pWord_pres,
    `TreeCalculus.Gat.n3pAx_valid, `TreeCalculus.Gat.n3pPres_prefix_sort, `TreeCalculus.Gat.n3pPres_prefix_op,
    `TreeCalculus.Gat.n3pPres_WF, `TreeCalculus.Gat.n3pPres_scoped, `TreeCalculus.Gat.n3pAx_pres,
    `TreeCalculus.Gat.n3pDec, `TreeCalculus.Gat.n3pDec_succ, `TreeCalculus.Gat.n3pApp,
    `TreeCalculus.Gat.n3pToGat, `TreeCalculus.Gat.n3pToGat_op, `TreeCalculus.Gat.n3pToGat_mem,
    `TreeCalculus.Gat.n3pToGat_word, `TreeCalculus.Gat.n3pInCtx, `TreeCalculus.Gat.n3pToGat_isModel,
    `TreeCalculus.Gat.n3pToGat_model, `TreeCalculus.Gat.n3pToGat_reflect, `TreeCalculus.Gat.n3pHom_crit,
    `TreeCalculus.Gat.n3pToGat_hom, `TreeCalculus.Gat.n3pCode, `TreeCalculus.Gat.n3pCode_map_dec_enc,
    `TreeCalculus.Gat.n3pCoded_holds, `TreeCalculus.Gat.n3pCodedPres, `TreeCalculus.Gat.n3pCodedModel,
    `TreeCalculus.Gat.n3pCodedModel_isModel, `TreeCalculus.Gat.n3pCodedModel_iff, `TreeCalculus.Gat.n3pCodedModel_op,
    `TreeCalculus.Gat.n3pMorph, `TreeCalculus.Gat.n3pMorph_get_op, `TreeCalculus.Gat.n3pMorph_image,
    `TreeCalculus.Gat.n3pMorph_ctx, `TreeCalculus.Gat.n3pMorph_srt, `TreeCalculus.Gat.n3pMorph_word,
    `TreeCalculus.Gat.n3pMorph_length, `TreeCalculus.Gat.n3pShape_of, `TreeCalculus.Gat.n3pMorph_shape,
    `TreeCalculus.Gat.n3pMorph_WF, `TreeCalculus.Gat.n3pMorph_square, `TreeCalculus.Gat.n3pMorph_mem,
    `TreeCalculus.Gat.n3pMorph_model, `TreeCalculus.Gat.n3pMorph_hom_restrict, `TreeCalculus.Gat.n3pExistsUnique,
    `TreeCalculus.Gat.n3pHom_id, `TreeCalculus.Gat.n3pHom_comp, `TreeCalculus.Gat.n3pHom_restrict,
    `TreeCalculus.Gat.n3pHom_ext, `TreeCalculus.Gat.n3pIso_ext, `TreeCalculus.Gat.n3pRestrict_id,
    `TreeCalculus.Gat.n3pRestrict_comp, `TreeCalculus.Gat.n3pGlue_cmp_left, `TreeCalculus.Gat.n3pGlue_cmp_right,
    `TreeCalculus.Gat.n3pGlueSquares, `TreeCalculus.Gat.n3pGlue_unique_hom, `TreeCalculus.Gat.n3pGlue_unique_iso,
    `TreeCalculus.Gat.n3pGlueSquares_left_needed, `TreeCalculus.Gat.n3pDescMor, `TreeCalculus.Gat.n3pDescMor_id,
    `TreeCalculus.Gat.n3pDescMor_comp, `TreeCalculus.Gat.n3pGlueMor, `TreeCalculus.Gat.n3pGlueMor_id,
    `TreeCalculus.Gat.n3pGlueMor_comp, `TreeCalculus.Gat.n3pRestrictMor, `TreeCalculus.Gat.n3pRestrictMor_id,
    `TreeCalculus.Gat.n3pGlue_restrictMor, `TreeCalculus.Gat.n3pCounitLeft, `TreeCalculus.Gat.n3pCounit,
    `TreeCalculus.Gat.n3pCounit_natural, `TreeCalculus.Gat.n3pFamily_compare, `TreeCalculus.Gat.n3pFamily_compare_square,
    `TreeCalculus.Gat.n3pFamily_unique, `TreeCalculus.Gat.n3pCocycle_refl, `TreeCalculus.Gat.n3pFamily_rebase,
    `TreeCalculus.Gat.n3pFamily_rebase_chart, `TreeCalculus.Gat.n3pFamily_rebase_trans, `TreeCalculus.Gat.n3pFamily_rebase_self,
    `TreeCalculus.Gat.n3pRebase_rawDiffer, `TreeCalculus.Gat.n3pRebase_nonidentity, `TreeCalculus.Gat.n3pAutLeft,
    `TreeCalculus.Gat.n3pAutRight, `TreeCalculus.Gat.n3pAutShared, `TreeCalculus.Gat.n3pAutGlue,
    `TreeCalculus.Gat.n3pAutFlip, `TreeCalculus.Gat.n3pAut_distinct, `TreeCalculus.Gat.n3pAut_not_unique
  ]

def binderTag : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict-implicit"
  | .instImplicit => "instance"

def kindTag : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"

end TreeCalculus.Gat.N3Audit

set_option pp.explicit true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.deepTerms true
set_option pp.maxSteps 100000000
set_option pp.fieldNotation false
set_option pp.proofs true

open TreeCalculus.Gat.N3Audit in
run_cmd do
  let env ← getEnv
  let mut found : Array Name := #[]
  let mut axUnion : NameSet := {}
  let mut total : Nat := 0
  for m in auditModules do
    let some idx := env.getModuleIdx? m | throwError m!"audit: module {m} not imported"
    let data := env.header.moduleData[idx.toNat]!
    let names := (data.constNames.filter fun n => !n.isInternal).qsort
      (fun a b => a.toString < b.toString)
    logInfo m!"=== module {m}: {names.size} non-internal constants ==="
    for n in names do
      total := total + 1
      let ci ← getConstInfo n
      let bs ← liftTermElabM <| forallTelescope ci.type fun xs _ => xs.mapM fun x => do
        let d ← x.fvarId!.getDecl
        let ty ← instantiateMVars d.type
        pure m!"({d.userName} : {ty}) [{binderTag d.binderInfo}]"
      let axs ← collectAxioms n
      for a in axs do
        axUnion := axUnion.insert a
      if n.getPrefix == `TreeCalculus.Gat then
        found := found.push n
      logInfo m!"[{kindTag ci}] {n}\n  universe params: {ci.levelParams}\n  type: {ci.type}\n  binders ({bs.size}): {MessageData.joinSep bs.toList "; "}\n  axioms: {axs.toList}"
  let missing := auditExpected.filter fun n => !found.contains n
  let extra := found.toList.filter fun n => !auditExpected.contains n
  logInfo m!"audit inventory: {total} non-internal constants enumerated; expected top-level {auditExpected.length}; found top-level {found.size}; missing {missing}; extra {extra}"
  logInfo m!"audit axiom union: {axUnion.toList}"
  unless missing.isEmpty do
    throwError "audit: expected declarations missing"
