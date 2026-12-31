/-
# An archive-rail extension of the eager tree table

**`historyTable`** extends all fifteen eager interactions. A live cell has
its ordinary auxiliary ports followed by one archive port for its principal
and one for each auxiliary. Every interaction creates exactly one `record`
cell. An inert `cap` closes the initial archive rail without entering the
ordinary computation. The cap kind stores only its port count; its ordered
archive attachments retain the input preorder. The record's
ordered ports retain both consumed cells' archive connections and
connect to the archive ports of every created live cell. Thus even erasure
leaves a record, and copied outputs have distinct structural attachments.
`historyTable_wellFormed`, `historyTable_deterministic`, and
**`historyTable_portChecked`** check linear coverage, deterministic dispatch,
and port polarity. `historyTable_covered` covers the live consumer/producer
pairs. Record principals are inert, so this is deliberately not coverage of
all opposite-polarity kinds.

This is an independent design. [disp] History ports, merge records, and wire
seams are precedents in `docs/interaction-nets/disp-ic.md` sections 2.5, 3.3,
and 3.6; no disp table or implementation is copied.

Not proved here. This table alone is not a globally injective rewrite
relation: in particular the ordinary K and leaf-triage wire joins have no
seam. Local recovery requires paired ordinary/archive boundary placements.
The cap construction and structural compiled-input recovery are in
`IxRevHistCompile` and `IxRevHistRecover`. A preserved full pairing invariant,
the record-labelled loop lemma on intermediate nets, erasure of the archive
rail on arbitrary runs, Salikhmetov reversibility, and RevTC remain open.
-/
import TreeCalculus.IxTreeReach

namespace TreeCalculus.Ix.Rev.Hist

/-- The fifteen eager entries, retained even when an interaction erases a leaf. -/
inductive Tag where
  | AL | AS | AF | TL | TS | TF | SelL | SelS | SelF | DL | DS | DF | EL | ES | EF
  deriving DecidableEq, Repr

/-- The eager rule whose choice the residual records. -/
def Tag.eager : Tag → Rule TC.treeSig
  | .AL => TC.ruleAL | .AS => TC.ruleAS | .AF => TC.ruleAF
  | .TL => TC.ruleTL | .TS => TC.ruleTS | .TF => TC.ruleTF
  | .SelL => TC.ruleSelL | .SelS => TC.ruleSelS | .SelF => TC.ruleSelF
  | .DL => TC.ruleDL | .DS => TC.ruleDS | .DF => TC.ruleDF
  | .EL => TC.ruleEL | .ES => TC.ruleES | .EF => TC.ruleEF

/-- Number of ordinary auxiliary ports on the left consumed cell. -/
def Tag.leftArity (t : Tag) : Nat := TC.treeSig.arity t.eager.left

/-- Number of ordinary auxiliary ports on the right consumed cell. -/
def Tag.rightArity (t : Tag) : Nat := TC.treeSig.arity t.eager.right

/-- Consumed archive ports: each consumed principal and all its auxiliaries. -/
def Tag.oldCount (t : Tag) : Nat := t.leftArity + t.rightArity + 2

/-- Total archive ports of a list of newly created live cells. -/
def archiveCount : List TC.treeSig.Kind → Nat
  | [] => 0
  | k :: ks => TC.treeSig.arity k + 1 + archiveCount ks

/-- Computational cells and persistent records with a rule-specific kind. -/
inductive Kind where
  | live : TC.treeSig.Kind → Kind
  | record : Tag → Kind
  | cap : Nat → Kind
  deriving DecidableEq

/-- Ordinary auxiliaries precede principal/archive and auxiliary/archive ports. -/
abbrev historySig : Signature where
  Kind := Kind
  arity := fun
    | .live k => 2 * TC.treeSig.arity k + 1
    | .record t => t.oldCount + archiveCount t.eager.rhs.kinds - 1
    | .cap n => n - 1
  kindDecEq := inferInstance

/-- Embed the eager part: cell zero is reserved for the residual. -/
def Tag.operational (t : Tag) : RPort → RPort
  | .cell k j => .cell (k + 1) j
  | .boundary i => .boundary
      (if i < t.leftArity then i else 2 * t.leftArity + 1 + (i - t.leftArity))

/-- Ordered connections from the consumed archive ports to the residual. -/
def Tag.oldLinks (t : Tag) : List (RPort × RPort) :=
  ((List.range (t.leftArity + 1)).map fun i =>
    (.boundary (t.leftArity + i), .cell 0 i)) ++
  ((List.range (t.rightArity + 1)).map fun i =>
    (.boundary (2 * t.leftArity + 1 + t.rightArity + i),
      .cell 0 (t.leftArity + 1 + i)))

/-- Every created live cell's archive ports attach to distinct residual slots. -/
def newLinks (cell offset : Nat) : List TC.treeSig.Kind → List (RPort × RPort)
  | [] => []
  | k :: ks =>
      ((List.range (TC.treeSig.arity k + 1)).map fun i =>
        (.cell cell (TC.treeSig.arity k + i + 1), .cell 0 (offset + i))) ++
      newLinks (cell + 1) (offset + TC.treeSig.arity k + 1) ks

/-- One eager interaction, with its consumed and produced archive incidences. -/
def Tag.rule (t : Tag) : Rule historySig where
  left := .live t.eager.left
  right := .live t.eager.right
  rhs :=
    { kinds := .record t :: t.eager.rhs.kinds.map Kind.live
      links := t.eager.rhs.links.map (fun e => (t.operational e.1, t.operational e.2)) ++
        t.oldLinks ++ newLinks 1 t.oldCount t.eager.rhs.kinds
      loops := t.eager.rhs.loops }

/-- Fixed table order, matching the eager table. -/
def tags : List Tag :=
  [.AL, .AS, .AF, .TL, .TS, .TF, .SelL, .SelS, .SelF, .DL, .DS, .DF, .EL, .ES, .EF]

/-- The archive-rail table. No rule consumes a residual. -/
def historyTable : Table historySig := tags.map Tag.rule

/-- Live ports retain eager polarity; archive ports face their residuals. -/
def historyPolarity : Polar.Assignment historySig where
  principal := fun
    | .live k => TC.producer k
    | .record _ => true
    | .cap _ => false
  auxiliary := fun k i => match k with
    | .live k => if i < TC.treeSig.arity k then TC.treePolarity.auxiliary k i else true
    | .record t => decide (i + 1 < t.oldCount)
    | .cap _ => false

/-- Every valid rule port occurs once, including every archive port. -/
theorem historyTable_wellFormed : WellFormed historyTable := by decide

/-- Each covered unordered kind pair has at most one entry; records and caps
are never consumed. -/
theorem historyTable_deterministic : Deterministic historyTable := by decide

/-- There are no same-kind active rules requiring a name-order choice. -/
theorem historyTable_selfSymmetric : SelfSymmetric historyTable := by decide

/-- Every principal interaction and every RHS wire has opposite colors. -/
theorem historyTable_portChecked : Polar.TableChecked historyPolarity historyTable := by decide

/-- Every eager rule has its corresponding archive rule. -/
theorem Tag.mem_table (t : Tag) : t.rule ∈ historyTable := by
  apply List.mem_map.mpr
  exact ⟨t, by cases t <;> decide, rfl⟩

/-- All fifteen ordinary consumer/constructor combinations remain covered. -/
theorem historyTable_covered (c p : TC.Kind) (hc : TC.consumer c = true)
    (hp : TC.producer p = true) :
    ∃ r ∈ historyTable, r.left = .live c ∧ r.right = .live p := by
  cases c <;> cases p <;> simp_all [TC.consumer, TC.producer]
  all_goals first
    | exact ⟨Tag.AL.rule, Tag.AL.mem_table, rfl, rfl⟩
    | exact ⟨Tag.AS.rule, Tag.AS.mem_table, rfl, rfl⟩
    | exact ⟨Tag.AF.rule, Tag.AF.mem_table, rfl, rfl⟩
    | exact ⟨Tag.TL.rule, Tag.TL.mem_table, rfl, rfl⟩
    | exact ⟨Tag.TS.rule, Tag.TS.mem_table, rfl, rfl⟩
    | exact ⟨Tag.TF.rule, Tag.TF.mem_table, rfl, rfl⟩
    | exact ⟨Tag.SelL.rule, Tag.SelL.mem_table, rfl, rfl⟩
    | exact ⟨Tag.SelS.rule, Tag.SelS.mem_table, rfl, rfl⟩
    | exact ⟨Tag.SelF.rule, Tag.SelF.mem_table, rfl, rfl⟩
    | exact ⟨Tag.DL.rule, Tag.DL.mem_table, rfl, rfl⟩
    | exact ⟨Tag.DS.rule, Tag.DS.mem_table, rfl, rfl⟩
    | exact ⟨Tag.DF.rule, Tag.DF.mem_table, rfl, rfl⟩
    | exact ⟨Tag.EL.rule, Tag.EL.mem_table, rfl, rfl⟩
    | exact ⟨Tag.ES.rule, Tag.ES.mem_table, rfl, rfl⟩
    | exact ⟨Tag.EF.rule, Tag.EF.mem_table, rfl, rfl⟩

/-- The eager table is precisely the list of recorded choices. -/
theorem eager_choices : tags.map Tag.eager = TC.eagerTable := rfl

end TreeCalculus.Ix.Rev.Hist
