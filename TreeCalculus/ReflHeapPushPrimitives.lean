/-
# Operational realization of the actual ordered heap primitives

The old scanners occur only in theorem specifications and numerical bounds.
The machine is the finite-control `rhpNext`: unary comparisons, copies and
row-by-row scans, with explicit continuations. Exact newest-first results are
preserved even for duplicate descriptors/memo keys and malformed references.

Not proved here: full evaluator simulation, representation construction from
source trees, wire emission/parsing, or the complete fixed-program separation.
The represented input heap includes a unary capacity word. Its maintenance
on fresh interning is operational; initial construction is a separate cost.
-/
import TreeCalculus.ReflHeapPushMachine

namespace TreeCalculus
namespace Tree

theorem rhpAndEqual_runs (a b c d : Nat) (k : rhpStack) :
    rhpRuns (.equal (rhpUnaryOf a) (rhpUnaryOf b)
        (.cellRight (rhpUnaryOf c) (rhpUnaryOf d) :: k))
      (.ret (.test (decide (a = b) && decide (c = d))) k) (a + b + c + d + 3) := by
  have he := rhpEqual_runs a b (.cellRight (rhpUnaryOf c) (rhpUnaryOf d) :: k)
  by_cases hab : a = b
  · have hp : rhpRuns (.equal (rhpUnaryOf a) (rhpUnaryOf b)
        (.cellRight (rhpUnaryOf c) (rhpUnaryOf d) :: k)) (.ret (.test true)
        (.cellRight (rhpUnaryOf c) (rhpUnaryOf d) :: k)) (a + b + 1) := by
      simpa only [hab, decide_true] using he
    have hs : rhpStep (.ret (.test true)
        (.cellRight (rhpUnaryOf c) (rhpUnaryOf d) :: k)) 0
        (.equal (rhpUnaryOf c) (rhpUnaryOf d) k) := rfl
    have h := rhpRuns_trans (rhpRuns_trans hp (rhpRuns_one hs)) (rhpEqual_runs c d k)
    apply rhpRuns_mono (by simpa [hab] using h)
    omega
  · have hp : rhpRuns (.equal (rhpUnaryOf a) (rhpUnaryOf b)
        (.cellRight (rhpUnaryOf c) (rhpUnaryOf d) :: k)) (.ret (.test false)
        (.cellRight (rhpUnaryOf c) (rhpUnaryOf d) :: k)) (a + b + 1) := by
      simpa only [decide_eq_false hab] using he
    have hs : rhpStep (.ret (.test false)
        (.cellRight (rhpUnaryOf c) (rhpUnaryOf d) :: k)) 0 (.ret (.test false) k) := rfl
    apply rhpRuns_mono (by simpa [hab] using rhpRuns_trans hp (rhpRuns_one hs))
    omega

theorem rhpCellEqual_runs (c d : r15HeapCell) (k : rhpStack) :
    rhpRuns (.cellEqual (rhpCellOf c) (rhpCellOf d) k)
      (.ret (.test (decide (c = d))) k) (r15HeapCell_words c + r15HeapCell_words d) := by
  cases c with
  | leaf =>
    cases d <;> apply rhpRuns_mono (rhpRuns_one (a := 0) (by rfl)) <;>
      simp only [r15HeapCell_words] <;> omega
  | stem a =>
    cases d with
    | leaf => exact rhpRuns_mono (rhpRuns_one (a := 0) (by rfl)) (by
        simp only [r15HeapCell_words]; omega)
    | stem b =>
      have hs : rhpStep (.cellEqual (rhpCellOf (.stem a)) (rhpCellOf (.stem b)) k)
          0 (.equal (rhpUnaryOf a) (rhpUnaryOf b) k) := rfl
      have h := rhpRuns_trans (rhpRuns_one hs) (rhpEqual_runs a b k)
      apply rhpRuns_mono (by simpa only [r15HeapCell.stem.injEq] using h)
      simp only [r15HeapCell_words]; omega
    | fork b e => exact rhpRuns_mono (rhpRuns_one (a := 0) (by rfl)) (by
        simp only [r15HeapCell_words]; omega)
  | fork a b =>
    cases d with
    | leaf => exact rhpRuns_mono (rhpRuns_one (a := 0) (by rfl)) (by
        simp only [r15HeapCell_words]; omega)
    | stem e => exact rhpRuns_mono (rhpRuns_one (a := 0) (by rfl)) (by
        simp only [r15HeapCell_words]; omega)
    | fork c d =>
      have hs : rhpStep (.cellEqual (rhpCellOf (.fork a b)) (rhpCellOf (.fork c d)) k)
          8 (.equal (rhpUnaryOf a) (rhpUnaryOf c)
            (.cellRight (rhpUnaryOf b) (rhpUnaryOf d) :: k)) := rfl
      have h := rhpRuns_trans (rhpRuns_one hs) (rhpAndEqual_runs a c b d k)
      apply rhpRuns_mono (by
        simpa only [r15HeapCell.fork.injEq, Bool.decide_and] using h)
      simp only [r15HeapCell_words]; omega

theorem rhpKeyEqual_runs (q j : r15HeapKey) (k : rhpStack) :
    rhpRuns (.keyEqual (rhpKeyOf q) (rhpKeyOf j) k)
      (.ret (.test (decide (q = j))) k) (r15HeapKey_words q + r15HeapKey_words j) := by
  have hs : rhpStep (.keyEqual (rhpKeyOf q) (rhpKeyOf j) k) 8
      (.equal (rhpUnaryOf q.functionRoot) (rhpUnaryOf j.functionRoot)
        (.cellRight (rhpUnaryOf q.argumentRoot) (rhpUnaryOf j.argumentRoot) :: k)) := rfl
  have h := rhpRuns_trans (rhpRuns_one hs)
    (rhpAndEqual_runs q.functionRoot j.functionRoot q.argumentRoot j.argumentRoot k)
  apply rhpRuns_mono
    (s := 1 + (q.functionRoot + j.functionRoot + q.argumentRoot + j.argumentRoot + 3)) (by
    cases q; cases j
    simpa only [r15HeapKey.mk.injEq, Bool.decide_and] using h)
  simp only [r15HeapKey_words]; omega

theorem rhpAndLess_runs (a b n : Nat) (k : rhpStack) :
    rhpRuns (.less (rhpUnaryOf a) (rhpUnaryOf n)
        (.checkRight (rhpUnaryOf b) (rhpUnaryOf n) :: k))
      (.ret (.test (decide (a < n) && decide (b < n))) k) (a + b + 3) := by
  have hl := rhpLess_short_runs a n (.checkRight (rhpUnaryOf b) (rhpUnaryOf n) :: k)
  by_cases ha : a < n
  · have hp : rhpRuns (.less (rhpUnaryOf a) (rhpUnaryOf n)
        (.checkRight (rhpUnaryOf b) (rhpUnaryOf n) :: k)) (.ret (.test true)
        (.checkRight (rhpUnaryOf b) (rhpUnaryOf n) :: k)) (a + 1) := by
      simpa only [decide_eq_true ha] using hl
    have hs : rhpStep (.ret (.test true)
        (.checkRight (rhpUnaryOf b) (rhpUnaryOf n) :: k)) 0
        (.less (rhpUnaryOf b) (rhpUnaryOf n) k) := rfl
    have h := rhpRuns_trans (rhpRuns_trans hp (rhpRuns_one hs)) (rhpLess_short_runs b n k)
    apply rhpRuns_mono (by simpa [ha] using h)
    omega
  · have hp : rhpRuns (.less (rhpUnaryOf a) (rhpUnaryOf n)
        (.checkRight (rhpUnaryOf b) (rhpUnaryOf n) :: k)) (.ret (.test false)
        (.checkRight (rhpUnaryOf b) (rhpUnaryOf n) :: k)) (a + 1) := by
      simpa only [decide_eq_false ha] using hl
    have hs : rhpStep (.ret (.test false)
        (.checkRight (rhpUnaryOf b) (rhpUnaryOf n) :: k)) 0 (.ret (.test false) k) := rfl
    apply rhpRuns_mono (by simpa [ha] using rhpRuns_trans hp (rhpRuns_one hs))
    omega

theorem rhpCheck_runs (c : r15HeapCell) (n : Nat) (k : rhpStack) :
    rhpRuns (.check (rhpCellOf c) (rhpUnaryOf n) k)
      (.ret (.test (r15HeapCell_valid n c)) k) (r15HeapCell_words c + 1) := by
  cases c with
  | leaf => exact rhpRuns_mono (rhpRuns_one (a := 0) (by rfl)) (by decide)
  | stem a =>
    have hs : rhpStep (.check (rhpCellOf (.stem a)) (rhpUnaryOf n) k) 0
        (.less (rhpUnaryOf a) (rhpUnaryOf n) k) := rfl
    exact rhpRuns_mono (rhpRuns_trans (rhpRuns_one hs) (rhpLess_short_runs a n k))
      (by simp only [r15HeapCell_words]; omega)
  | fork a b =>
    have hs : rhpStep (.check (rhpCellOf (.fork a b)) (rhpUnaryOf n) k) 8
        (.less (rhpUnaryOf a) (rhpUnaryOf n)
          (.checkRight (rhpUnaryOf b) (rhpUnaryOf n) :: k)) := rfl
    exact rhpRuns_mono (rhpRuns_trans (rhpRuns_one hs) (rhpAndLess_runs a b n k))
      (by simp only [r15HeapCell_words]; omega)

/-- Unconditional on heap validity: bad addresses terminate with none. The
cached capacity is part of the representation, not computed in one step. -/
theorem rhpRead_runs (H : r15HeapStore) (a : Nat) (k : rhpStack) :
    rhpRuns (.read (rhpStoreOf H) (rhpUnaryOf H.length) (rhpUnaryOf a) k)
      (.ret (.read ((r15HeapRead H a).1.map rhpCellOf)) k) (r15HeapRead H a).2 := by
  induction H with
  | nil => exact rhpRuns_one (a := 0) (by rfl)
  | cons c H ih =>
    let f := rhpFrame.readCompare (rhpCellOf c) (rhpStoreOf H)
      (rhpUnaryOf H.length) (rhpUnaryOf a)
    have hs : rhpStep
        (.read (rhpStoreOf (c :: H)) (rhpUnaryOf (c :: H).length) (rhpUnaryOf a) k) 8
        (.equal (rhpUnaryOf a) (rhpUnaryOf H.length) (f :: k)) := rfl
    have he := rhpRuns_trans (rhpRuns_one hs) (rhpEqual_runs a H.length (f :: k))
    by_cases ha : a = H.length
    · have hp : rhpRuns
          (.read (rhpStoreOf (c :: H)) (rhpUnaryOf (c :: H).length) (rhpUnaryOf a) k)
          (.ret (.test true) (f :: k)) (1 + (a + H.length + 1)) := by
        simpa only [decide_eq_true ha] using he
      have hr : rhpStep (.ret (.test true) (f :: k)) 0
          (.ret (.read (some (rhpCellOf c))) k) := rfl
      apply rhpRuns_mono (by
        simpa only [r15HeapRead, ite_eq_left ha, Option.map_some] using
          rhpRuns_trans hp (rhpRuns_one hr))
      simp only [r15HeapRead, ite_eq_left ha]; omega
    · have hp : rhpRuns
          (.read (rhpStoreOf (c :: H)) (rhpUnaryOf (c :: H).length) (rhpUnaryOf a) k)
          (.ret (.test false) (f :: k)) (1 + (a + H.length + 1)) := by
        simpa only [decide_eq_false ha] using he
      have hr : rhpStep (.ret (.test false) (f :: k)) 0
          (.read (rhpStoreOf H) (rhpUnaryOf H.length) (rhpUnaryOf a) k) := rfl
      apply rhpRuns_mono (by
        simpa only [r15HeapRead, ite_eq_right ha] using
          rhpRuns_trans (rhpRuns_trans hp (rhpRuns_one hr)) ih)
      simp only [r15HeapRead, ite_eq_right ha]; omega

/-- First matching descriptor, including duplicates; allocation indices are
the older tail's capacity, never newest-first list positions. -/
theorem rhpFind_runs (H : r15HeapStore) (c : r15HeapCell) (k : rhpStack) :
    rhpRuns (.find (rhpStoreOf H) (rhpUnaryOf H.length) (rhpCellOf c) k)
      (.ret (.address ((r15HeapFindCell H c).1.map rhpUnaryOf)) k)
      (r15HeapFindCell H c).2 := by
  induction H with
  | nil => exact rhpRuns_one (a := 0) (by rfl)
  | cons d H ih =>
    let f := rhpFrame.findCompare (rhpStoreOf H) (rhpUnaryOf H.length) (rhpCellOf c)
    have hs : rhpStep (.find (rhpStoreOf (d :: H)) (rhpUnaryOf (d :: H).length)
        (rhpCellOf c) k) 8 (.cellEqual (rhpCellOf c) (rhpCellOf d) (f :: k)) := rfl
    have he := rhpRuns_trans (rhpRuns_one hs) (rhpCellEqual_runs c d (f :: k))
    by_cases hc : c = d
    · have hp : rhpRuns
          (.find (rhpStoreOf (d :: H)) (rhpUnaryOf (d :: H).length) (rhpCellOf c) k)
          (.ret (.test true) (f :: k))
          (1 + (r15HeapCell_words c + r15HeapCell_words d)) := by
        simpa only [decide_eq_true hc] using he
      have hr : rhpStep (.ret (.test true) (f :: k)) 0
          (.ret (.address (some (rhpUnaryOf H.length))) k) := rfl
      apply rhpRuns_mono (by
        simpa only [r15HeapFindCell, ite_eq_left hc, Option.map_some] using
          rhpRuns_trans hp (rhpRuns_one hr))
      simp only [r15HeapFindCell, ite_eq_left hc]; omega
    · have hp : rhpRuns
          (.find (rhpStoreOf (d :: H)) (rhpUnaryOf (d :: H).length) (rhpCellOf c) k)
          (.ret (.test false) (f :: k))
          (1 + (r15HeapCell_words c + r15HeapCell_words d)) := by
        simpa only [decide_eq_false hc] using he
      have hr : rhpStep (.ret (.test false) (f :: k)) 0
          (.find (rhpStoreOf H) (rhpUnaryOf H.length) (rhpCellOf c) k) := rfl
      apply rhpRuns_mono (by
        simpa only [r15HeapFindCell, ite_eq_right hc] using
          rhpRuns_trans (rhpRuns_trans hp (rhpRuns_one hr)) ih)
      simp only [r15HeapFindCell, ite_eq_right hc]; omega

/-- Full ordered two-root key lookup. A hit copies its entire unary result;
duplicate authentic rows are neither deleted nor treated as an ideal set. -/
theorem rhpMemo_runs (M : r15HeapMemo) (q : r15HeapKey) (k : rhpStack) :
    rhpRuns (.memo (rhpMemoOf M) (rhpKeyOf q) k)
      (.ret (.address ((r15HeapMemoRead M q).1.map rhpUnaryOf)) k)
      (2 * (r15HeapMemoRead M q).2) := by
  induction M with
  | nil => exact rhpRuns_mono (rhpRuns_one (a := 0) (by rfl)) (by simp [r15HeapMemoRead])
  | cons row M ih =>
    obtain ⟨j, r⟩ := row
    let f := rhpFrame.memoCompare (rhpMemoOf M) (rhpKeyOf q) (rhpUnaryOf r)
    have hs : rhpStep (.memo (rhpMemoOf ((j, r) :: M)) (rhpKeyOf q) k) 8
        (.keyEqual (rhpKeyOf q) (rhpKeyOf j) (f :: k)) := rfl
    have he := rhpRuns_trans (rhpRuns_one hs) (rhpKeyEqual_runs q j (f :: k))
    by_cases hq : q = j
    · have hp : rhpRuns (.memo (rhpMemoOf ((j, r) :: M)) (rhpKeyOf q) k)
          (.ret (.test true) (f :: k))
          (1 + (r15HeapKey_words q + r15HeapKey_words j)) := by
        simpa only [decide_eq_true hq] using he
      have hr : rhpStep (.ret (.test true) (f :: k)) 8
          (.copy (rhpUnaryOf r) [] (.memoCopied :: k)) := rfl
      have hf : rhpStep (.ret (.unary (rhpUnaryOf r)) (.memoCopied :: k)) 0
          (.ret (.address (some (rhpUnaryOf r))) k) := rfl
      have h := rhpRuns_trans
        (rhpRuns_trans (rhpRuns_trans hp (rhpRuns_one hr)) (rhpCopy_runs r (.memoCopied :: k)))
        (rhpRuns_one hf)
      apply rhpRuns_mono (by
        simpa only [r15HeapMemoRead, ite_eq_left hq, Option.map_some] using h)
      simp only [r15HeapMemoRead, ite_eq_left hq]; omega
    · have hp : rhpRuns (.memo (rhpMemoOf ((j, r) :: M)) (rhpKeyOf q) k)
          (.ret (.test false) (f :: k))
          (1 + (r15HeapKey_words q + r15HeapKey_words j)) := by
        simpa only [decide_eq_false hq] using he
      have hr : rhpStep (.ret (.test false) (f :: k)) 0
          (.memo (rhpMemoOf M) (rhpKeyOf q) k) := rfl
      apply rhpRuns_mono (by
        simpa only [r15HeapMemoRead, ite_eq_right hq] using
          rhpRuns_trans (rhpRuns_trans hp (rhpRuns_one hr)) ih)
      simp only [r15HeapMemoRead, ite_eq_right hq, Nat.mul_add]; omega

/-- A fresh descriptor is really constructed after copying its unary fields.
The old descriptor is not simply consed as an atomic allocation operation. -/
theorem rhpClone_runs (c : r15HeapCell) (k : rhpStack) :
    rhpRuns (.clone (rhpCellOf c) k) (.ret (.cell (rhpCellOf c)) k)
      (r15HeapCell_words c + 2) := by
  cases c with
  | leaf => exact rhpRuns_mono (rhpRuns_one (a := 1) (by rfl)) (by decide)
  | stem a =>
    have hs : rhpStep (.clone (rhpCellOf (.stem a)) k) 8
        (.copy (rhpUnaryOf a) [] (.stemCopied :: k)) := rfl
    have hr : rhpStep (.ret (.unary (rhpUnaryOf a)) (.stemCopied :: k)) 2
        (.ret (.cell (rhpCellOf (.stem a))) k) := rfl
    apply rhpRuns_mono
      (rhpRuns_trans (rhpRuns_trans (rhpRuns_one hs) (rhpCopy_runs a (.stemCopied :: k)))
        (rhpRuns_one hr))
    simp only [r15HeapCell_words]; omega
  | fork a b =>
    have hs : rhpStep (.clone (rhpCellOf (.fork a b)) k) 8
        (.copy (rhpUnaryOf a) [] (.forkLeft (rhpUnaryOf b) :: k)) := rfl
    have hm : rhpStep (.ret (.unary (rhpUnaryOf a)) (.forkLeft (rhpUnaryOf b) :: k)) 8
        (.copy (rhpUnaryOf b) [] (.forkRight (rhpUnaryOf a) :: k)) := rfl
    have hr : rhpStep (.ret (.unary (rhpUnaryOf b)) (.forkRight (rhpUnaryOf a) :: k)) 3
        (.ret (.cell (rhpCellOf (.fork a b))) k) := rfl
    have h := rhpRuns_trans (rhpRuns_trans
      (rhpRuns_trans (rhpRuns_trans (rhpRuns_one hs)
        (rhpCopy_runs a (.forkLeft (rhpUnaryOf b) :: k))) (rhpRuns_one hm))
      (rhpCopy_runs b (.forkRight (rhpUnaryOf a) :: k))) (rhpRuns_one hr)
    exact rhpRuns_mono h (by simp only [r15HeapCell_words]; omega)

def rhpInternOf (q : r15HeapInternResult) : rhpInternResult :=
  ⟨rhpUnaryOf q.root, rhpStoreOf q.store, rhpUnaryOf q.store.length⟩

def rhpInternBudget (H : r15HeapStore) (c : r15HeapCell) : Nat :=
  2 * r15HeapCell_words c + 7 + (r15HeapFindCell H c).2

theorem rhpIntern_runs (H : r15HeapStore) (c : r15HeapCell) (k : rhpStack) :
    rhpRuns (.intern (rhpStoreOf H) (rhpUnaryOf H.length) (rhpCellOf c) k)
      (.ret (.intern ((r15HeapIntern H c).map rhpInternOf)) k) (rhpInternBudget H c) := by
  let checked := rhpFrame.internChecked (rhpStoreOf H) (rhpUnaryOf H.length) (rhpCellOf c)
  let found := rhpFrame.internFound (rhpStoreOf H) (rhpUnaryOf H.length) (rhpCellOf c)
  have hs : rhpStep
      (.intern (rhpStoreOf H) (rhpUnaryOf H.length) (rhpCellOf c) k) 8
      (.check (rhpCellOf c) (rhpUnaryOf H.length) (checked :: k)) := rfl
  have hc := rhpRuns_trans (rhpRuns_one hs) (rhpCheck_runs c H.length (checked :: k))
  by_cases hv : r15HeapCell_valid H.length c = true
  · have hp : rhpRuns
        (.intern (rhpStoreOf H) (rhpUnaryOf H.length) (rhpCellOf c) k)
        (.ret (.test true) (checked :: k))
        (1 + (r15HeapCell_words c + 1)) := by simpa only [hv] using hc
    have ht : rhpStep (.ret (.test true) (checked :: k)) 8
        (.find (rhpStoreOf H) (rhpUnaryOf H.length) (rhpCellOf c) (found :: k)) := rfl
    have hf := rhpRuns_trans (rhpRuns_trans hp (rhpRuns_one ht)) (rhpFind_runs H c (found :: k))
    cases he : (r15HeapFindCell H c).1 with
    | some a =>
      have hret : rhpStep (.ret (.address (some (rhpUnaryOf a))) (found :: k)) 0
          (.ret (.intern (some ⟨rhpUnaryOf a, rhpStoreOf H, rhpUnaryOf H.length⟩)) k) := rfl
      have h := rhpRuns_trans (by simpa only [he, Option.map_some] using hf) (rhpRuns_one hret)
      apply rhpRuns_mono (by simpa only [r15HeapIntern, hv, Bool.true_eq, ite_true, he,
        Option.map_some, rhpInternOf] using h)
      dsimp only [rhpInternBudget]; omega
    | none =>
      let cloned := rhpFrame.internCloned (rhpStoreOf H) (rhpUnaryOf H.length)
      have ht : rhpStep (.ret (.address none) (found :: k)) 8
          (.clone (rhpCellOf c) (cloned :: k)) := rfl
      have hret : rhpStep (.ret (.cell (rhpCellOf c)) (cloned :: k)) 4
          (.ret (.intern (some ⟨rhpUnaryOf H.length, rhpStoreOf (c :: H),
            rhpUnaryOf (c :: H).length⟩)) k) := rfl
      have h := rhpRuns_trans (rhpRuns_trans
        (rhpRuns_trans (by simpa only [he, Option.map_none] using hf) (rhpRuns_one ht))
        (rhpClone_runs c (cloned :: k))) (rhpRuns_one hret)
      apply rhpRuns_mono (by simpa only [r15HeapIntern, hv, Bool.true_eq, ite_true, he,
        Option.map_some, rhpInternOf] using h)
      dsimp only [rhpInternBudget]; omega
  · have hfalse : r15HeapCell_valid H.length c = false := Bool.eq_false_iff.2 hv
    have hp : rhpRuns
        (.intern (rhpStoreOf H) (rhpUnaryOf H.length) (rhpCellOf c) k)
        (.ret (.test false) (checked :: k))
        (1 + (r15HeapCell_words c + 1)) := by simpa only [hfalse] using hc
    have ht : rhpStep (.ret (.test false) (checked :: k)) 0 (.ret (.intern none) k) := rfl
    apply rhpRuns_mono (by simpa only [r15HeapIntern, hfalse, Bool.false_eq_true, ite_false,
      Option.map_none] using rhpRuns_trans hp (rhpRuns_one ht))
    dsimp only [rhpInternBudget]; omega

theorem rhpInternBudget_paid {H : r15HeapStore} {c : r15HeapCell}
    {q : r15HeapInternResult} (h : r15HeapIntern H c = some q) :
    rhpInternBudget H c ≤ 2 * q.steps + 7 := by
  obtain ⟨_, hq⟩ := r15HeapIntern_cases h
  rcases hq with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
  all_goals dsimp only [rhpInternBudget]; omega

/-- A failed validation has a real finite path and retained allocation total;
Option failure in the old algorithm does not erase this machine evidence. -/
theorem rhpIntern_invalid_runs {H : r15HeapStore} {c : r15HeapCell}
    (h : r15HeapCell_valid H.length c = false) (k : rhpStack) :
    rhpRuns (.intern (rhpStoreOf H) (rhpUnaryOf H.length) (rhpCellOf c) k)
      (.ret (.intern none) k) (r15HeapCell_words c + 3) := by
  let f := rhpFrame.internChecked (rhpStoreOf H) (rhpUnaryOf H.length) (rhpCellOf c)
  have hs : rhpStep (.intern (rhpStoreOf H) (rhpUnaryOf H.length) (rhpCellOf c) k) 8
      (.check (rhpCellOf c) (rhpUnaryOf H.length) (f :: k)) := rfl
  have hp := rhpRuns_trans (rhpRuns_one hs) (rhpCheck_runs c H.length (f :: k))
  have ht : rhpStep (.ret (.test false) (f :: k)) 0 (.ret (.intern none) k) := rfl
  have hr := rhpRuns_trans (by simpa only [h] using hp) (rhpRuns_one ht)
  exact rhpRuns_mono hr (by omega)

end Tree
end TreeCalculus
