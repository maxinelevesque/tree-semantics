import TreeCalculus.ToposLogic

namespace TreeCalculus

universe u v

/-! ## An abstract machine for tree application

Application is run by a machine whose step is a fixed case analysis, with no
recursion. Recursion in the evaluator becomes a stack of frames. This is the
form in which evaluation is visibly an iteration, which is what makes it
partial recursive on codes. -/

namespace Tree

/-- Machine state "apply `a` to `b`, then continue with stack `K`". -/
def mAp (a b K : Tree) : Tree := fork leaf (fork (fork a b) K)
/-- Machine state "return `v` to stack `K`". -/
def mRet (v K : Tree) : Tree := fork (stem leaf) (fork v K)
/-- Frame: having computed `x z`, compute `y z` next. -/
def frS1 (y z : Tree) : Tree := fork leaf (fork y z)
/-- Frame: apply the stored function to the value returned. -/
def frS2 (xz : Tree) : Tree := fork (stem leaf) xz
/-- Frame: apply the value returned to the stored argument. -/
def frA (v : Tree) : Tree := fork (stem (stem leaf)) v

/-- One step of the machine. -/
def mstep : Tree → Tree
  | fork leaf (fork (fork leaf z) K) => mRet (stem z) K
  | fork leaf (fork (fork (stem u) z) K) => mRet (fork u z) K
  | fork leaf (fork (fork (fork leaf y) _) K) => mRet y K
  | fork leaf (fork (fork (fork (stem x) y) z) K) => mAp x z (fork (frS1 y z) K)
  | fork leaf (fork (fork (fork (fork w _) _) leaf) K) => mRet w K
  | fork leaf (fork (fork (fork (fork _ x) _) (stem u)) K) => mAp x u K
  | fork leaf (fork (fork (fork (fork _ _) y) (fork u v)) K) => mAp y u (fork (frA v) K)
  | fork (stem leaf) (fork v (fork (fork leaf (fork y z)) K)) => mAp y z (fork (frS2 v) K)
  | fork (stem leaf) (fork v (fork (fork (stem leaf) xz) K)) => mAp xz v K
  | fork (stem leaf) (fork v (fork (fork (stem (stem leaf)) w) K)) => mAp v w K
  | s => s

/-- Iterate the step. -/
def miter : Nat → Tree → Tree
  | 0, s => s
  | n + 1, s => mstep (miter n s)

theorem miter_add (n m : Nat) (s : Tree) : miter (n + m) s = miter m (miter n s) := by
  induction m with
  | zero => rfl
  | succ m ih => show mstep (miter (n + m) s) = mstep (miter m (miter n s)); rw [ih]

theorem miter_succ' (n : Nat) (s : Tree) : miter (n + 1) s = miter n (mstep s) := by
  have := miter_add 1 n s
  rw [Nat.add_comm] at this
  exact this

/-- **The machine simulates evaluation.** If `a` applied to `b` evaluates to
`r`, the machine started on `a`, `b` with any stack returns `r` to that
stack after finitely many steps. -/
theorem Eval.machine {a b r : Tree} (h : Eval a b r) :
    ∀ K, ∃ n, miter n (mAp a b K) = mRet r K := by
  induction h with
  | leaf z => intro K; exact ⟨1, rfl⟩
  | stem u z => intro K; exact ⟨1, rfl⟩
  | k y z => intro K; exact ⟨1, rfl⟩
  | @s x y z xz yz r _ _ _ ih1 ih2 ih3 =>
    intro K
    obtain ⟨n1, h1⟩ := ih1 (fork (frS1 y z) K)
    obtain ⟨n2, h2⟩ := ih2 (fork (frS2 xz) K)
    obtain ⟨n3, h3⟩ := ih3 K
    refine ⟨1 + n1 + 1 + n2 + 1 + n3, ?_⟩
    rw [miter_add, miter_add, miter_add, miter_add, miter_add]
    have e1 : miter 1 (mAp (fork (Tree.stem x) y) z K) = mAp x z (fork (frS1 y z) K) := rfl
    rw [e1, h1]
    have e2 : miter 1 (mRet xz (fork (frS1 y z) K)) = mAp y z (fork (frS2 xz) K) := rfl
    rw [e2, h2]
    have e3 : miter 1 (mRet yz (fork (frS2 xz) K)) = mAp xz yz K := rfl
    rw [e3, h3]
  | tleaf w x y => intro K; exact ⟨1, rfl⟩
  | @tstem w x y u r _ ih =>
    intro K
    obtain ⟨n, hn⟩ := ih K
    refine ⟨1 + n, ?_⟩
    rw [miter_add]
    have e1 : miter 1 (mAp (fork (fork w x) y) (Tree.stem u) K) = mAp x u K := rfl
    rw [e1, hn]
  | @tfork w x y u v yu r _ _ ih1 ih2 =>
    intro K
    obtain ⟨n1, h1⟩ := ih1 (fork (frA v) K)
    obtain ⟨n2, h2⟩ := ih2 K
    refine ⟨1 + n1 + 1 + n2, ?_⟩
    rw [miter_add, miter_add, miter_add]
    have e1 : miter 1 (mAp (fork (fork w x) y) (fork u v) K) = mAp y u (fork (frA v) K) := rfl
    rw [e1, h1]
    have e2 : miter 1 (mRet yu (fork (frA v) K)) = mAp yu v K := rfl
    rw [e2, h2]

/-- A returned value on the empty stack is a fixed point of the step. -/
theorem mstep_halt (v : Tree) : mstep (mRet v leaf) = mRet v leaf := rfl

theorem miter_halt (v : Tree) : ∀ n, miter n (mRet v leaf) = mRet v leaf
  | 0 => rfl
  | n + 1 => by show mstep (miter n (mRet v leaf)) = _; rw [miter_halt v n]; rfl

end Tree


/-! ## Arithmetic for codes, as partial recursive functions -/

/-- Pairing: `pr a b = 2^a (2b + 1)`. -/
def pr : Nat → Nat → Nat
  | 0, b => 2 * b + 1
  | a + 1, b => 2 * pr a b

theorem lt_pr : ∀ a b, a < pr a b
  | 0, b => by show 0 < 2 * b + 1; omega
  | a + 1, b => by have := lt_pr a b; show a + 1 < 2 * pr a b; omega

/-- Halve while even. -/
def fstep (q : Nat) : Nat := if q % 2 = 0 then q / 2 else q

def oddPartF : Nat → Nat → Nat
  | 0, p => p
  | k + 1, p => fstep (oddPartF k p)

def valF : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, p => if oddPartF k p % 2 = 0 then valF k p + 1 else valF k p

theorem oddPartF_pr (a b : Nat) : ∀ k, oddPartF k (pr a b) = pr (a - k) b
  | 0 => rfl
  | k + 1 => by
    show fstep (oddPartF k (pr a b)) = _
    rw [oddPartF_pr a b k]
    cases h : a - k with
    | zero =>
      have e : a - (k + 1) = 0 := by omega
      rw [e]
      show fstep (2 * b + 1) = 2 * b + 1
      unfold fstep
      have : (2 * b + 1) % 2 ≠ 0 := by omega
      simp
    | succ j =>
      have e : a - (k + 1) = j := by omega
      rw [e]
      show fstep (2 * pr j b) = pr j b
      unfold fstep
      have h1 : (2 * pr j b) % 2 = 0 := by omega
      have h2 : (2 * pr j b) / 2 = pr j b := by omega
      simp [h1, h2]

theorem valF_pr_le (a b : Nat) : ∀ k, k ≤ a → valF k (pr a b) = k
  | 0, _ => rfl
  | k + 1, hk => by
    show (if oddPartF k (pr a b) % 2 = 0 then valF k (pr a b) + 1 else valF k (pr a b)) = k + 1
    rw [oddPartF_pr, valF_pr_le a b k (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, a - k = j + 1 := ⟨a - k - 1, by omega⟩
    rw [hj]
    have : (2 * pr j b) % 2 = 0 := by omega
    show (if (2 * pr j b) % 2 = 0 then k + 1 else k) = k + 1
    simp [this]

theorem valF_pr_ge (a b : Nat) : ∀ k, a ≤ k → valF k (pr a b) = a := by
  intro k hk
  induction k with
  | zero =>
    have : a = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    cases Nat.lt_or_ge k a with
    | inl hlt =>
      have : k + 1 = a := by omega
      subst this
      exact valF_pr_le _ b (k + 1) (Nat.le_refl _)
    | inr hge =>
      show (if oddPartF k (pr a b) % 2 = 0 then valF k (pr a b) + 1 else valF k (pr a b)) = a
      rw [oddPartF_pr, ih hge]
      have e : a - k = 0 := by omega
      rw [e]
      have : (2 * b + 1) % 2 ≠ 0 := by omega
      show (if (2 * b + 1) % 2 = 0 then a + 1 else a) = a
      simp

/-- Left and right inverses of the pairing. -/
def unL (p : Nat) : Nat := valF p p
def unR (p : Nat) : Nat := (oddPartF p p - 1) / 2

theorem unL_pr (a b : Nat) : unL (pr a b) = a :=
  valF_pr_ge a b _ (Nat.le_of_lt (lt_pr a b))

theorem unR_pr (a b : Nat) : unR (pr a b) = b := by
  unfold unR
  rw [oddPartF_pr]
  have e : a - pr a b = 0 := by have := lt_pr a b; omega
  rw [e]
  show (2 * b + 1 - 1) / 2 = b
  omega

namespace PRec

/-- Composition with one, two or three inner functions. -/
def c1 (f g : PRec) : PRec := .comp 1 f (fun _ => g)
def c2 (f g h : PRec) : PRec := .comp 2 f (fun i => if i.val = 0 then g else h)
def c3 (f g h k : PRec) : PRec :=
  .comp 3 f (fun i => if i.val = 0 then g else if i.val = 1 then h else k)

theorem c1_ev {f g : PRec} {xs : List Nat} {y r : Nat} (hg : g.Ev xs y) (hf : f.Ev [y] r) :
    (c1 f g).Ev xs r :=
  Ev.comp (fun _ => y) (fun _ => hg) hf

theorem c2_ev {f g h : PRec} {xs : List Nat} {y1 y2 r : Nat} (hg : g.Ev xs y1)
    (hh : h.Ev xs y2) (hf : f.Ev [y1, y2] r) : (c2 f g h).Ev xs r :=
  Ev.comp (fun i => if i.val = 0 then y1 else y2)
    (fun i => match i with
      | ⟨0, _⟩ => hg
      | ⟨1, _⟩ => hh) hf

theorem c3_ev {f g h k : PRec} {xs : List Nat} {y1 y2 y3 r : Nat} (hg : g.Ev xs y1)
    (hh : h.Ev xs y2) (hk : k.Ev xs y3) (hf : f.Ev [y1, y2, y3] r) : (c3 f g h k).Ev xs r :=
  Ev.comp (fun i => if i.val = 0 then y1 else if i.val = 1 then y2 else y3)
    (fun i => match i with
      | ⟨0, _⟩ => hg
      | ⟨1, _⟩ => hh
      | ⟨2, _⟩ => hk) hf

theorem proj0 (x : Nat) (xs : List Nat) : (proj 0).Ev (x :: xs) x := Ev.proj rfl
theorem proj1 (x y : Nat) (xs : List Nat) : (proj 1).Ev (x :: y :: xs) y := Ev.proj rfl
theorem proj2 (x y z : Nat) (xs : List Nat) : (proj 2).Ev (x :: y :: z :: xs) z := Ev.proj rfl
theorem proj3 (x y z w : Nat) (xs : List Nat) : (proj 3).Ev (x :: y :: z :: w :: xs) w :=
  Ev.proj rfl

def addP : PRec := prec (proj 0) (c1 succ (proj 1))
theorem addP_ev : ∀ n m, addP.Ev [n, m] (n + m)
  | 0, m => by rw [Nat.zero_add]; exact Ev.precZero (proj0 _ _)
  | n + 1, m => by
    have e : n + 1 + m = (n + m) + 1 := by omega
    rw [e]
    exact Ev.precSucc (addP_ev n m) (c1_ev (proj1 _ _ _) (Ev.succ _ _))

def doubleP : PRec := prec zero (c1 succ (c1 succ (proj 1)))
theorem doubleP_ev : ∀ n, doubleP.Ev [n] (2 * n)
  | 0 => Ev.precZero (Ev.zero _)
  | n + 1 => by
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [e]
    exact Ev.precSucc (doubleP_ev n) (c1_ev (c1_ev (proj1 _ _ _) (Ev.succ _ _)) (Ev.succ _ _))

def stemP : PRec := c1 succ doubleP
theorem stemP_ev (n : Nat) : stemP.Ev [n] (2 * n + 1) := c1_ev (doubleP_ev n) (Ev.succ _ _)

def predP : PRec := prec zero (proj 0)
theorem predP_ev : ∀ n, predP.Ev [n] (n - 1)
  | 0 => Ev.precZero (Ev.zero _)
  | n + 1 => Ev.precSucc (predP_ev n) (proj0 _ _)

def notP : PRec := prec (c1 succ zero) zero
theorem notP_ev : ∀ n, notP.Ev [n] (if n = 0 then 1 else 0)
  | 0 => Ev.precZero (c1_ev (Ev.zero _) (Ev.succ _ _))
  | n + 1 => Ev.precSucc (notP_ev n) (Ev.zero _)

def parP : PRec := prec zero (c1 notP (proj 1))
theorem parP_ev : ∀ n, parP.Ev [n] (n % 2)
  | 0 => Ev.precZero (Ev.zero _)
  | n + 1 => by
    have e : (n + 1) % 2 = if n % 2 = 0 then 1 else 0 := by
      cases Nat.mod_two_eq_zero_or_one n with
      | inl h => rw [h]; simp; omega
      | inr h => rw [h]; simp; omega
    rw [e]
    exact Ev.precSucc (parP_ev n) (c1_ev (proj1 _ _ _) (notP_ev _))

def halfP : PRec := prec zero (c2 addP (proj 1) (c1 parP (proj 0)))
theorem halfP_ev : ∀ n, halfP.Ev [n] (n / 2)
  | 0 => Ev.precZero (Ev.zero _)
  | n + 1 => by
    have e : (n + 1) / 2 = n / 2 + n % 2 := by omega
    rw [e]
    exact Ev.precSucc (halfP_ev n)
      (c2_ev (proj1 _ _ _) (c1_ev (proj0 _ _) (parP_ev n)) (addP_ev _ _))

def ifzP : PRec := prec (proj 0) (proj 3)
theorem ifzP_ev (c a b : Nat) : ifzP.Ev [c, a, b] (if c = 0 then a else b) := by
  cases c with
  | zero => exact Ev.precZero (proj0 _ _)
  | succ c =>
    have key : ∀ k, ifzP.Ev [k + 1, a, b] b := by
      intro k
      induction k with
      | zero => exact Ev.precSucc (Ev.precZero (proj0 _ _)) (proj3 _ _ _ _ _)
      | succ k ih => exact Ev.precSucc ih (proj3 _ _ _ _ _)
    simpa using key c

def prP : PRec := prec (c1 stemP (proj 0)) (c1 doubleP (proj 1))
theorem prP_ev : ∀ a b, prP.Ev [a, b] (pr a b)
  | 0, b => Ev.precZero (c1_ev (proj0 _ _) (stemP_ev b))
  | a + 1, b => Ev.precSucc (prP_ev a b) (c1_ev (proj1 _ _ _) (doubleP_ev _))

def forkP : PRec := c1 doubleP prP
theorem forkP_ev (a b : Nat) : forkP.Ev [a, b] (2 * pr a b) := c1_ev (prP_ev a b) (doubleP_ev _)

def fstepP : PRec := c3 ifzP parP halfP (proj 0)
theorem fstepP_ev (q : Nat) : fstepP.Ev [q] (fstep q) :=
  c3_ev (parP_ev q) (halfP_ev q) (proj0 _ _) (ifzP_ev _ _ _)

def oddPartP : PRec := prec (proj 0) (c1 fstepP (proj 1))
theorem oddPartP_ev : ∀ k p, oddPartP.Ev [k, p] (oddPartF k p)
  | 0, _ => Ev.precZero (proj0 _ _)
  | k + 1, p => Ev.precSucc (oddPartP_ev k p) (c1_ev (proj1 _ _ _) (fstepP_ev _))

def valP : PRec :=
  prec zero (c3 ifzP (c1 parP (c2 oddPartP (proj 0) (proj 2))) (c1 succ (proj 1)) (proj 1))
theorem valP_ev : ∀ k p, valP.Ev [k, p] (valF k p)
  | 0, _ => Ev.precZero (Ev.zero _)
  | k + 1, p =>
    Ev.precSucc (valP_ev k p)
      (c3_ev (c1_ev (c2_ev (proj0 _ _) (proj2 _ _ _ _) (oddPartP_ev k p)) (parP_ev _))
        (c1_ev (proj1 _ _ _) (Ev.succ _ _)) (proj1 _ _ _) (ifzP_ev _ _ _))

def unLP : PRec := c2 valP (proj 0) (proj 0)
theorem unLP_ev (p : Nat) : unLP.Ev [p] (unL p) := c2_ev (proj0 _ _) (proj0 _ _) (valP_ev p p)

def unRP : PRec := c1 halfP (c1 predP (c2 oddPartP (proj 0) (proj 0)))
theorem unRP_ev (p : Nat) : unRP.Ev [p] (unR p) :=
  c1_ev (c1_ev (c2_ev (proj0 _ _) (proj0 _ _) (oddPartP_ev p p)) (predP_ev _)) (halfP_ev _)

end PRec


/-! ## The machine step on codes is partial recursive -/

namespace Tree

/-- The code of a tree as a number. -/
def code : Tree → Nat
  | leaf => 0
  | stem t => 2 * code t + 1
  | fork t u => 2 * pr (code t) (code u)

/-- Left and right children of the code of a fork. -/
def dL (n : Nat) : Nat := unL (n / 2)
def dR (n : Nat) : Nat := unR (n / 2)

theorem code_leaf : code leaf = 0 := rfl

theorem dL_fork (t u : Tree) : dL (code (fork t u)) = code t := by
  show unL (2 * pr (code t) (code u) / 2) = code t
  have : 2 * pr (code t) (code u) / 2 = pr (code t) (code u) := by omega
  rw [this, unL_pr]

theorem dR_fork (t u : Tree) : dR (code (fork t u)) = code u := by
  show unR (2 * pr (code t) (code u) / 2) = code u
  have : 2 * pr (code t) (code u) / 2 = pr (code t) (code u) := by omega
  rw [this, unR_pr]

theorem half_stem (t : Tree) : code (stem t) / 2 = code t := by
  show (2 * code t + 1) / 2 = code t
  omega

theorem par_stem (t : Tree) : code (stem t) % 2 = 1 := by
  show (2 * code t + 1) % 2 = 1
  omega

theorem par_fork (t u : Tree) : code (fork t u) % 2 = 0 := by
  show (2 * pr (code t) (code u)) % 2 = 0
  omega

theorem code_fork_ne (t u : Tree) : code (fork t u) ≠ 0 := by
  have := lt_pr (code t) (code u)
  show 2 * pr (code t) (code u) ≠ 0
  omega

theorem code_stem_ne (t : Tree) : code (stem t) ≠ 0 := by
  show 2 * code t + 1 ≠ 0
  omega

/-- A small language of unary functions on codes. -/
inductive U where
  | id : U
  | zero : U
  | comp : U → U → U
  | half : U
  | par : U
  | cL : U
  | cR : U
  | stemC : U → U
  | forkC : U → U → U
  | ifz : U → U → U → U

/-- The function a term denotes. -/
def U.eval : U → Nat → Nat
  | .id, n => n
  | .zero, _ => 0
  | .comp f g, n => U.eval f (U.eval g n)
  | .half, n => n / 2
  | .par, n => n % 2
  | .cL, n => dL n
  | .cR, n => dR n
  | .stemC u, n => 2 * U.eval u n + 1
  | .forkC u v, n => 2 * pr (U.eval u n) (U.eval v n)
  | .ifz c a b, n => if U.eval c n = 0 then U.eval a n else U.eval b n

/-- Each term as a partial recursive function. -/
def U.toPRec : U → PRec
  | .id => .proj 0
  | .zero => .zero
  | .comp f g => PRec.c1 (U.toPRec f) (U.toPRec g)
  | .half => PRec.halfP
  | .par => PRec.parP
  | .cL => PRec.c1 PRec.unLP PRec.halfP
  | .cR => PRec.c1 PRec.unRP PRec.halfP
  | .stemC u => PRec.c1 PRec.stemP (U.toPRec u)
  | .forkC u v => PRec.c2 PRec.forkP (U.toPRec u) (U.toPRec v)
  | .ifz c a b => PRec.c3 PRec.ifzP (U.toPRec c) (U.toPRec a) (U.toPRec b)

theorem U.toPRec_ev : ∀ (u : U) (n : Nat), (U.toPRec u).Ev [n] (U.eval u n)
  | .id, _ => PRec.proj0 _ _
  | .zero, _ => PRec.Ev.zero _
  | .comp f g, n => PRec.c1_ev (U.toPRec_ev g n) (U.toPRec_ev f _)
  | .half, n => PRec.halfP_ev n
  | .par, n => PRec.parP_ev n
  | .cL, n => PRec.c1_ev (PRec.halfP_ev n) (PRec.unLP_ev _)
  | .cR, n => PRec.c1_ev (PRec.halfP_ev n) (PRec.unRP_ev _)
  | .stemC u, n => PRec.c1_ev (U.toPRec_ev u n) (PRec.stemP_ev _)
  | .forkC u v, n => PRec.c2_ev (U.toPRec_ev u n) (U.toPRec_ev v n) (PRec.forkP_ev _ _)
  | .ifz c a b, n =>
    PRec.c3_ev (U.toPRec_ev c n) (U.toPRec_ev a n) (U.toPRec_ev b n) (PRec.ifzP_ev _ _ _)

def uRet (v K : U) : U := .forkC (.stemC .zero) (.forkC v K)
def uAp (a b K : U) : U := .forkC .zero (.forkC (.forkC a b) K)
def uS1 (y z : U) : U := .forkC .zero (.forkC y z)
def uS2 (xz : U) : U := .forkC (.stemC .zero) xz
def uA (v : U) : U := .forkC (.stemC (.stemC .zero)) v
def uX : U := .comp .cL .cR
def uK : U := .comp .cR .cR
def uAa : U := .comp .cL uX
def uB : U := .comp .cR uX
def uP : U := .comp .cL uAa
def uY : U := .comp .cR uAa

/-- The step on a state of the form "apply". -/
def stepAp : U :=
  .ifz uAa (uRet (.stemC uB) uK)
    (.ifz (.comp .par uAa)
      (.ifz uP (uRet uY uK)
        (.ifz (.comp .par uP)
          (.ifz uB (uRet (.comp .cL uP) uK)
            (.ifz (.comp .par uB)
              (uAp uY (.comp .cL uB) (.forkC (uA (.comp .cR uB)) uK))
              (uAp (.comp .cR uP) (.comp .half uB) uK)))
          (uAp (.comp .half uP) uB (.forkC (uS1 uY uB) uK))))
      (uRet (.forkC (.comp .half uAa) uB) uK))

def uFr : U := .comp .cL uK
def uK' : U := .comp .cR uK
def uFt : U := .comp .cL uFr
def uFp : U := .comp .cR uFr

/-- The step on a state of the form "return". -/
def stepRet : U :=
  .ifz uK .id
    (.ifz uFt (uAp (.comp .cL uFp) (.comp .cR uFp) (.forkC (uS2 uX) uK'))
      (.ifz (.comp .half uFt) (uAp uFp uX uK') (uAp uX uFp uK')))

/-- The machine step, on codes. -/
def stepU : U := .ifz .cL stepAp stepRet

/-- Well-formed stacks and states. -/
inductive IsStack : Tree → Prop where
  | nil : IsStack leaf
  | s1 (y z K) : IsStack K → IsStack (fork (frS1 y z) K)
  | s2 (xz K) : IsStack K → IsStack (fork (frS2 xz) K)
  | a (v K) : IsStack K → IsStack (fork (frA v) K)

inductive IsState : Tree → Prop where
  | ap (a b K) : IsStack K → IsState (mAp a b K)
  | ret (v K) : IsStack K → IsState (mRet v K)

/-- The step preserves well-formed states. -/
theorem mstep_state {s : Tree} (h : IsState s) : IsState (mstep s) := by
  cases h with
  | ap a b K hK =>
    cases a with
    | leaf => exact .ret _ _ hK
    | stem u => exact .ret _ _ hK
    | fork p y =>
      cases p with
      | leaf => exact .ret _ _ hK
      | stem x => exact .ap _ _ _ (.s1 y b K hK)
      | fork w x =>
        cases b with
        | leaf => exact .ret _ _ hK
        | stem u => exact .ap _ _ _ hK
        | fork u v => exact .ap _ _ _ (.a v K hK)
  | ret v K hK =>
    cases hK with
    | nil => exact .ret v leaf .nil
    | s1 y z K hK => exact .ap _ _ _ (.s2 v K hK)
    | s2 xz K hK => exact .ap _ _ _ hK
    | a w K hK => exact .ap _ _ _ hK

end Tree


namespace Tree

/-- **The code-level step agrees with the machine step.** -/
theorem stepU_spec {s : Tree} (h : IsState s) : U.eval stepU (code s) = code (mstep s) := by
  have hf := code_fork_ne
  have hs := code_stem_ne
  cases h with
  | ap a b K hK =>
    cases a with
    | leaf =>
      simp [stepU, stepAp, uRet, uX, uK, uAa, uB, U.eval, mAp, dL_fork, dR_fork, code_leaf]
      rfl
    | stem u =>
      simp [stepU, stepAp, uRet, uX, uK, uAa, uB, U.eval, mAp, dL_fork, dR_fork, code_leaf,
        par_stem, half_stem, hs]
      rfl
    | fork p y =>
      cases p with
      | leaf =>
        simp [stepU, stepAp, uRet, uX, uK, uAa, uB, uP, uY, U.eval, mAp, dL_fork, dR_fork,
          code_leaf, par_fork, hf]
        rfl
      | stem x =>
        simp [stepU, stepAp, uAp, uS1, uX, uK, uAa, uB, uP, uY, U.eval, mAp, dL_fork, dR_fork,
          code_leaf, par_fork, par_stem, half_stem, hf, hs]
        rfl
      | fork w x =>
        cases b with
        | leaf =>
          simp [stepU, stepAp, uRet, uX, uK, uAa, uB, uP, uY, U.eval, mAp, dL_fork, dR_fork,
            code_leaf, par_fork, hf]
          rfl
        | stem u =>
          simp [stepU, stepAp, uAp, uX, uK, uAa, uB, uP, uY, U.eval, mAp, dL_fork, dR_fork,
            code_leaf, par_fork, par_stem, half_stem, hf, hs]
          rfl
        | fork u v =>
          simp [stepU, stepAp, uAp, uA, uX, uK, uAa, uB, uP, uY, U.eval, mAp, dL_fork, dR_fork,
            code_leaf, par_fork, hf]
          rfl
  | ret v K hK =>
    cases hK with
    | nil =>
      simp [stepU, stepRet, uK, U.eval, mRet, dL_fork, dR_fork, code_leaf, hs]
      rfl
    | s1 y z K hK =>
      simp [stepU, stepRet, uAp, uS2, uX, uK, uFr, uK', uFt, uFp, U.eval, mRet, frS1, dL_fork,
        dR_fork, code_leaf, hf, hs]
      rfl
    | s2 xz K hK =>
      simp [stepU, stepRet, uAp, uX, uK, uFr, uK', uFt, uFp, U.eval, mRet, frS2, dL_fork,
        dR_fork, code_leaf, half_stem, hf, hs]
      rfl
    | a w K hK =>
      simp [stepU, stepRet, uAp, uX, uK, uFr, uK', uFt, uFp, U.eval, mRet, frA, dL_fork,
        dR_fork, half_stem, hf, hs]
      rfl

end Tree


/-! ## Tree application is partial recursive on codes -/

theorem exists_least (P : Nat → Prop) : ∀ n, P n → ∃ m, P m ∧ ∀ k, k < m → ¬ P k
  | n, h => by
    cases Classical.em (∃ k, k < n ∧ P k) with
    | inl hk =>
      obtain ⟨k, hkn, hPk⟩ := hk
      exact exists_least P k hPk
    | inr hk => exact ⟨n, h, fun k hkn hPk => hk ⟨k, hkn, hPk⟩⟩

namespace Tree

/-- Iteration of the step on codes. -/
def citer : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => U.eval stepU (citer n s)

theorem citer_code {s : Tree} (h : IsState s) :
    ∀ n, citer n (code s) = code (miter n s) ∧ IsState (miter n s)
  | 0 => ⟨rfl, h⟩
  | n + 1 => by
    obtain ⟨e, hst⟩ := citer_code h n
    refine ⟨?_, mstep_state hst⟩
    show U.eval stepU (citer n (code s)) = code (mstep (miter n s))
    rw [e, stepU_spec hst]

def iterP : PRec := .prec (.proj 0) (PRec.c1 (U.toPRec stepU) (.proj 1))

theorem iterP_ev : ∀ n s, iterP.Ev [n, s] (citer n s)
  | 0, _ => PRec.Ev.precZero (PRec.proj0 _ _)
  | n + 1, s => PRec.Ev.precSucc (iterP_ev n s) (PRec.c1_ev (PRec.proj1 _ _ _) (U.toPRec_ev _ _))

/-- Zero exactly on the states "return to the empty stack". -/
def haltU : U := .ifz .cL (.stemC .zero) (.ifz uK .zero (.stemC .zero))

theorem haltU_spec {s : Tree} (h : IsState s) :
    (U.eval haltU (code s) = 0 ∧ ∃ v, s = mRet v leaf)
    ∨ (U.eval haltU (code s) = 1 ∧ ¬ ∃ v, s = mRet v leaf) := by
  have hf := code_fork_ne
  have hs := code_stem_ne
  cases h with
  | ap a b K hK =>
    right
    refine ⟨by simp [haltU, U.eval, mAp, dL_fork, code_leaf], ?_⟩
    rintro ⟨v, hv⟩
    cases hv
  | ret v K hK =>
    cases hK with
    | nil =>
      left
      exact ⟨by simp [haltU, uK, U.eval, mRet, dL_fork, dR_fork, code_leaf, hs], v, rfl⟩
    | s1 y z K hK =>
      right
      refine ⟨by simp [haltU, uK, U.eval, mRet, dL_fork, dR_fork, hf, hs], ?_⟩
      rintro ⟨v', hv'⟩
      cases hv'
    | s2 xz K hK =>
      right
      refine ⟨by simp [haltU, uK, U.eval, mRet, dL_fork, dR_fork, hf, hs], ?_⟩
      rintro ⟨v', hv'⟩
      cases hv'
    | a w K hK =>
      right
      refine ⟨by simp [haltU, uK, U.eval, mRet, dL_fork, dR_fork, hf, hs], ?_⟩
      rintro ⟨v', hv'⟩
      cases hv'

def testP : PRec := PRec.c1 (U.toPRec haltU) iterP

theorem testP_ev (n s : Nat) : testP.Ev [n, s] (U.eval haltU (citer n s)) :=
  PRec.c1_ev (iterP_ev n s) (U.toPRec_ev _ _)

/-- The initial state, from the codes of the two trees. -/
def initP : PRec :=
  PRec.c2 PRec.forkP .zero (PRec.c2 PRec.forkP (PRec.c2 PRec.forkP (.proj 0) (.proj 1)) .zero)

theorem initP_ev (a b : Tree) : initP.Ev [code a, code b] (code (mAp a b leaf)) :=
  PRec.c2_ev (PRec.Ev.zero _)
    (PRec.c2_ev (PRec.c2_ev (PRec.proj0 _ _) (PRec.proj1 _ _ _) (PRec.forkP_ev _ _))
      (PRec.Ev.zero _) (PRec.forkP_ev _ _))
    (PRec.forkP_ev _ _)

/-- **Application on codes**, as a partial recursive function: build the
initial state, search for the first step at which the machine has halted,
run that many steps, and read off the result. -/
def evalP : PRec :=
  PRec.c1 (U.toPRec (.comp .cL .cR)) (PRec.c2 iterP (PRec.c1 (.mu testP) initP) initP)

/-- **Tree application is partial recursive on codes.** -/
theorem app_partrec {a b r : Tree} (h : Eval a b r) : evalP.Ev [code a, code b] (code r) := by
  have hst : IsState (mAp a b leaf) := .ap a b leaf .nil
  obtain ⟨n, hn⟩ := h.machine leaf
  obtain ⟨n0, ⟨v, hv⟩, hmin⟩ :=
    exists_least (fun k => ∃ v, miter k (mAp a b leaf) = mRet v leaf) n ⟨r, hn⟩
  have hle : n0 ≤ n := Nat.le_of_not_lt fun hlt => hmin n hlt ⟨r, hn⟩
  have hvr : v = r := by
    have e : miter n (mAp a b leaf) = mRet v leaf := by
      have : n = n0 + (n - n0) := by omega
      rw [this, miter_add, hv, miter_halt]
    rw [hn] at e
    cases e
    rfl
  subst hvr
  have hcode : ∀ k, citer k (code (mAp a b leaf)) = code (miter k (mAp a b leaf)) :=
    fun k => (citer_code hst k).1
  have hmu : (PRec.mu testP).Ev [code (mAp a b leaf)] n0 := by
    refine PRec.Ev.mu (fun _ => 0) ?_ ?_
    · have ht := testP_ev n0 (code (mAp a b leaf))
      rw [hcode, hv] at ht
      rcases haltU_spec (IsState.ret v leaf .nil) with ⟨e, _⟩ | ⟨_, hno⟩
      · rwa [e] at ht
      · exact absurd ⟨v, rfl⟩ hno
    · intro k hk
      have ht := testP_ev k (code (mAp a b leaf))
      rw [hcode] at ht
      rcases haltU_spec (citer_code hst k).2 with ⟨_, hyes⟩ | ⟨e, _⟩
      · exact absurd hyes (hmin k hk)
      · rwa [e] at ht
  have hiter := iterP_ev n0 (code (mAp a b leaf))
  rw [hcode, hv] at hiter
  have hres := U.toPRec_ev (.comp .cL .cR) (code (mRet v leaf))
  have e : U.eval (.comp .cL .cR) (code (mRet v leaf)) = code v := by
    simp [U.eval, mRet, dL_fork, dR_fork]
  rw [e] at hres
  exact PRec.c1_ev (PRec.c2_ev (PRec.c1_ev (initP_ev a b) hmu) (initP_ev a b) hiter) hres

end Tree


namespace Tree
open Expr

theorem pr_inj {a b a' b' : Nat} (h : pr a b = pr a' b') : a = a' ∧ b = b' := by
  constructor
  · have := congrArg unL h
    rwa [unL_pr, unL_pr] at this
  · have := congrArg unR h
    rwa [unR_pr, unR_pr] at this

/-- **The coding of trees as numbers is injective.** -/
theorem code_injective : ∀ t s : Tree, code t = code s → t = s
  | leaf, leaf, _ => rfl
  | leaf, stem s, h => absurd h.symm (code_stem_ne s)
  | leaf, fork s u, h => absurd h.symm (code_fork_ne s u)
  | stem t, leaf, h => absurd h (code_stem_ne t)
  | stem t, stem s, h => by
    have e : 2 * code t + 1 = 2 * code s + 1 := h
    rw [code_injective t s (by omega)]
  | stem t, fork s u, h => by
    have e : 2 * code t + 1 = 2 * pr (code s) (code u) := h
    omega
  | fork t u, leaf, h => absurd h (code_fork_ne t u)
  | fork t u, stem s, h => by
    have e : 2 * pr (code t) (code u) = 2 * code s + 1 := h
    omega
  | fork t u, fork s v, h => by
    have e : 2 * pr (code t) (code u) = 2 * pr (code s) (code v) := h
    obtain ⟨h1, h2⟩ := pr_inj (show pr (code t) (code u) = pr (code s) (code v) by omega)
    rw [code_injective t s h1, code_injective u v h2]

/-- Every partial recursive function of one argument is computed by a tree
applied directly to the numeral, exactly: the tree returns the numeral of the
value where the function is defined and has no result elsewhere. In
particular, on numerals it returns only numerals. -/
theorem partrec_tree_fn (c : PRec) :
    ∃ t : Tree, (∀ m r, c.Ev [m] r ↔ Eval t (num m) (num r))
      ∧ ∀ m v, Eval t (num m) v → ∃ r, v = num r := by
  obtain ⟨t, ht⟩ := prec_exact_num c
  refine ⟨t, fun m r => ⟨fun h => (ht m (num r)).mpr ⟨r, rfl, h⟩, fun h => ?_⟩,
    fun m v h => ?_⟩
  · obtain ⟨r', e, h'⟩ := (ht m (num r)).mp h
    rw [num_injective _ _ e]
    exact h'
  · obtain ⟨r, e, _⟩ := (ht m v).mp h
    exact ⟨r, e⟩

end Tree


/-! ## The numeric step is exact

The machine computes nothing that evaluation does not, the graph of a
partial recursive code is single-valued, and so application on codes is
exactly the partial recursive function `evalP`. -/

namespace Tree

/-- What a stack does with a returned value, in terms of evaluation. -/
inductive StackEval : Tree → Tree → Tree → Prop where
  | nil (v) : StackEval leaf v v
  | s1 {y z K v yz w r} : Eval y z yz → Eval v yz w → StackEval K w r →
      StackEval (fork (fork leaf (fork y z)) K) v r
  | s2 {xz K v w r} : Eval xz v w → StackEval K w r →
      StackEval (fork (fork (stem leaf) xz) K) v r
  | a {u K v w r} : Eval v u w → StackEval K w r →
      StackEval (fork (fork (stem (stem leaf)) u) K) v r

/-- The final result a state leads to, in terms of evaluation. -/
inductive StateEval : Tree → Tree → Prop where
  | ap {a b K w r} : Eval a b w → StackEval K w r →
      StateEval (fork leaf (fork (fork a b) K)) r
  | ret {v K r} : StackEval K v r → StateEval (fork (stem leaf) (fork v K)) r

theorem mstep_back {s r : Tree} (hs : IsState s) (h : StateEval (mstep s) r) : StateEval s r := by
  cases hs with
  | ap a b K hK =>
    cases a with
    | leaf =>
      have h' : StateEval (fork (stem leaf) (fork (stem b) K)) r := h
      cases h' with | ret hst => exact .ap (Eval.leaf b) hst
    | stem u =>
      have h' : StateEval (fork (stem leaf) (fork (fork u b) K)) r := h
      cases h' with | ret hst => exact .ap (Eval.stem u b) hst
    | fork p y =>
      cases p with
      | leaf =>
        have h' : StateEval (fork (stem leaf) (fork y K)) r := h
        cases h' with | ret hst => exact .ap (Eval.k y b) hst
      | stem x =>
        have h' : StateEval (fork leaf (fork (fork x b) (fork (fork leaf (fork y b)) K))) r := h
        cases h' with
        | ap hxz hst => cases hst with | s1 hyz hw hK' => exact .ap (Eval.s hxz hyz hw) hK'
      | fork w x =>
        cases b with
        | leaf =>
          have h' : StateEval (fork (stem leaf) (fork w K)) r := h
          cases h' with | ret hst => exact .ap (Eval.tleaf w x y) hst
        | stem u =>
          have h' : StateEval (fork leaf (fork (fork x u) K)) r := h
          cases h' with | ap hxu hst => exact .ap (Eval.tstem hxu) hst
        | fork u v =>
          have h' : StateEval
              (fork leaf (fork (fork y u) (fork (fork (stem (stem leaf)) v) K))) r := h
          cases h' with
          | ap hyu hst => cases hst with | a hv hK' => exact .ap (Eval.tfork hyu hv) hK'
  | ret v K hK =>
    cases hK with
    | nil => exact h
    | s1 y z K' hK' =>
      have h' : StateEval (fork leaf (fork (fork y z) (fork (fork (stem leaf) v) K'))) r := h
      cases h' with
      | ap hyz hst => cases hst with | s2 hw hK'' => exact .ret (.s1 hyz hw hK'')
    | s2 xz K' hK' =>
      have h' : StateEval (fork leaf (fork (fork xz v) K')) r := h
      cases h' with | ap hw hst => exact .ret (.s2 hw hst)
    | a u K' hK' =>
      have h' : StateEval (fork leaf (fork (fork v u) K')) r := h
      cases h' with | ap hw hst => exact .ret (.a hw hst)

theorem miter_back {r : Tree} : ∀ (n : Nat) (s : Tree), IsState s → StateEval (miter n s) r →
    StateEval s r
  | 0, _, _, h => h
  | n + 1, s, hs, h => by
    rw [miter_succ'] at h
    exact mstep_back hs (miter_back n (mstep s) (mstep_state hs) h)

/-- **The machine is sound.** If it halts with `v`, then `a` applied to `b`
evaluates to `v`. -/
theorem machine_sound {a b v : Tree} {n : Nat} (h : miter n (mAp a b leaf) = mRet v leaf) :
    Eval a b v := by
  have h0 : StateEval (miter n (mAp a b leaf)) v := by
    rw [h]
    exact .ret (.nil v)
  have h1 : StateEval (fork leaf (fork (fork a b) leaf)) v :=
    miter_back n _ (.ap a b leaf .nil) h0
  cases h1 with
  | ap hw hst => cases hst; exact hw

end Tree

namespace PRec

/-- **A code denotes a partial function.** -/
theorem Ev.det {c : PRec} {xs : List Nat} {r r' : Nat} (h : c.Ev xs r) (h' : c.Ev xs r') :
    r = r' := by
  induction h generalizing r' with
  | zero xs => cases h'; rfl
  | succ x xs => cases h'; rfl
  | proj hv => cases h' with | proj hv' => exact Option.some.inj (hv.symm.trans hv')
  | comp ys _ _ ihg ihf =>
    cases h' with
    | comp ys' hgs' hf' =>
      have e : ys = ys' := funext fun i => ihg i (hgs' i)
      subst e
      exact ihf hf'
  | precZero _ ih => cases h' with | precZero hf' => exact ih hf'
  | precSucc _ _ ihp ihg =>
    cases h' with
    | precSucc hp' hg' =>
      cases ihp hp'
      exact ihg hg'
  | @mu f xs n vs h0 hlt ih0 ihlt =>
    cases h' with
    | mu vs' h0' hlt' =>
      cases Nat.lt_trichotomy n r' with
      | inl hlt1 =>
        have := ih0 (hlt' n hlt1)
        omega
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
          have := ihlt r' hgt h0'
          omega

theorem c1_inv {f g : PRec} {xs : List Nat} {r : Nat} (h : (c1 f g).Ev xs r) :
    ∃ y, g.Ev xs y ∧ f.Ev [y] r := by
  cases h with
  | comp ys hgs hf => exact ⟨ys 0, hgs 0, hf⟩

theorem c2_inv {f g h : PRec} {xs : List Nat} {r : Nat} (hc : (c2 f g h).Ev xs r) :
    ∃ y1 y2, g.Ev xs y1 ∧ h.Ev xs y2 ∧ f.Ev [y1, y2] r := by
  cases hc with
  | comp ys hgs hf => exact ⟨ys 0, ys 1, hgs 0, hgs 1, hf⟩

end PRec

namespace Tree

/-- **Converse of the numeric step.** Whatever `evalP` returns on two codes
is the code of the value of the application. -/
theorem app_partrec_conv {a b : Tree} {n : Nat} (h : evalP.Ev [code a, code b] n) :
    ∃ r, n = code r ∧ Eval a b r := by
  have hst : IsState (mAp a b leaf) := .ap a b leaf .nil
  obtain ⟨y, h2, hres⟩ := PRec.c1_inv h
  obtain ⟨k, s, hk, hs, hit⟩ := PRec.c2_inv h2
  cases hs.det (initP_ev a b)
  obtain ⟨s', hs', hmu⟩ := PRec.c1_inv hk
  cases hs'.det (initP_ev a b)
  cases hmu with
  | mu vs h0 hlt =>
    have e0 := h0.det (testP_ev k (code (mAp a b leaf)))
    obtain ⟨hc, hstk⟩ := citer_code hst k
    rw [hc] at e0
    rcases haltU_spec hstk with ⟨_, v, hv⟩ | ⟨e1, _⟩
    · refine ⟨v, ?_, machine_sound hv⟩
      have ey := hit.det (iterP_ev k (code (mAp a b leaf)))
      rw [hc, hv] at ey
      subst ey
      have en := hres.det (U.toPRec_ev (.comp .cL .cR) (code (mRet v leaf)))
      rw [en]
      simp [U.eval, mRet, dL_fork, dR_fork]
    · omega

/-- **Tree application is exactly a partial recursive function on codes.** -/
theorem app_partrec_iff (a b : Tree) (n : Nat) :
    evalP.Ev [code a, code b] n ↔ ∃ r, n = code r ∧ Eval a b r :=
  ⟨app_partrec_conv, fun ⟨_, e, h⟩ => e ▸ app_partrec h⟩

end Tree


/-! ## Church–Turing, exactly

Trees on numerals and partial recursive functions of one argument have the
same graphs. In the direction from trees, the value of the tree is decoded by
a search for the numeral whose code it is, so a tree that returns something
other than a numeral gives a program with no value there. -/

namespace PRec

/-- Truncated subtraction: `monusP [k, a] = a - k`. -/
def monusP : PRec := prec (proj 0) (c1 predP (proj 1))

theorem monusP_ev (a : Nat) : ∀ k, monusP.Ev [k, a] (a - k)
  | 0 => by rw [Nat.sub_zero]; exact Ev.precZero (proj0 _ _)
  | k + 1 => by
    have e : a - (k + 1) = a - k - 1 := by omega
    rw [e]
    exact Ev.precSucc (monusP_ev a k) (c1_ev (proj1 _ _ _) (predP_ev _))

/-- Distance: `distP [x, y] = (x - y) + (y - x)`, zero exactly when `x = y`. -/
def distP : PRec := c2 addP (c2 monusP (proj 1) (proj 0)) (c2 monusP (proj 0) (proj 1))

theorem distP_ev (x y : Nat) : distP.Ev [x, y] ((x - y) + (y - x)) :=
  c2_ev (c2_ev (proj1 _ _ _) (proj0 _ _) (monusP_ev _ _))
    (c2_ev (proj0 _ _) (proj1 _ _ _) (monusP_ev _ _)) (addP_ev _ _)

end PRec

namespace Tree

/-- A constant, as a partial recursive function. -/
def constP : Nat → PRec
  | 0 => .zero
  | n + 1 => PRec.c1 .succ (constP n)

theorem constP_ev : ∀ (N : Nat) (xs : List Nat), (constP N).Ev xs N
  | 0, xs => PRec.Ev.zero xs
  | n + 1, xs => PRec.c1_ev (constP_ev n xs) (PRec.Ev.succ _ _)

/-- The code of a numeral, from the number. -/
def numCodeP : PRec := .prec .zero (PRec.c1 PRec.stemP (.proj 1))

theorem numCodeP_ev : ∀ m, numCodeP.Ev [m] (code (num m))
  | 0 => PRec.Ev.precZero (PRec.Ev.zero _)
  | m + 1 => PRec.Ev.precSucc (numCodeP_ev m) (PRec.c1_ev (PRec.proj1 _ _ _) (PRec.stemP_ev _))

/-- The function searched by the decoder: on `[k, n]`, the distance between
the code of the numeral `k` and `n`. -/
def decodeF : PRec := PRec.c2 PRec.distP (PRec.c1 numCodeP (.proj 0)) (.proj 1)

theorem decodeF_ev (k n : Nat) :
    decodeF.Ev [k, n] ((code (num k) - n) + (n - code (num k))) :=
  PRec.c2_ev (PRec.c1_ev (PRec.proj0 _ _) (numCodeP_ev k)) (PRec.proj1 _ _ _) (PRec.distP_ev _ _)

/-- The number, from the code of its numeral: search for the numeral whose
code it is. On a number that codes no numeral the search does not end. -/
def decodeP : PRec := .mu decodeF

/-- **The decoder is exact.** It returns `r` on `n` exactly when `n` is the
code of the numeral `r`. -/
theorem decodeP_iff (n r : Nat) : decodeP.Ev [n] r ↔ code (num r) = n := by
  constructor
  · intro h
    cases h with
    | mu vs h0 _ =>
      have e := h0.det (decodeF_ev r n)
      omega
  · rintro rfl
    refine PRec.Ev.mu (fun k => (code (num k) - code (num r)) + (code (num r) - code (num k)) - 1)
      ?_ fun k hk => ?_
    · have h := decodeF_ev r (code (num r))
      rwa [Nat.sub_self, Nat.add_zero] at h
    · have hne : code (num k) ≠ code (num r) := fun e =>
        absurd (num_injective _ _ (code_injective _ _ e)) (Nat.ne_of_lt hk)
      have h := decodeF_ev k (code (num r))
      have e : (code (num k) - code (num r)) + (code (num r) - code (num k))
          = (code (num k) - code (num r)) + (code (num r) - code (num k)) - 1 + 1 := by omega
      rwa [e] at h

theorem decodeP_ev (r : Nat) : decodeP.Ev [code (num r)] r := (decodeP_iff _ r).mpr rfl

/-- The decoder has no value on the code of a tree that is not a numeral. -/
theorem decodeP_not_num {v : Tree} (hv : ∀ r, v ≠ num r) (r : Nat) : ¬ decodeP.Ev [code v] r :=
  fun h => hv r (code_injective _ _ ((decodeP_iff _ r).mp h)).symm

/-- **Every function on numbers computed by a tree is partial recursive,
exactly.** The program is defined at `m` exactly when the tree returns a
numeral on the numeral `m`, with the same value. -/
theorem tree_fn_partrec (t : Tree) :
    ∃ c : PRec, ∀ m r, c.Ev [m] r ↔ Eval t (num m) (num r) := by
  refine ⟨PRec.c1 decodeP (PRec.c2 evalP (constP (code t)) numCodeP), fun m r => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨y, h2, hd⟩ := PRec.c1_inv h
    obtain ⟨y1, y2, hy1, hy2, hev⟩ := PRec.c2_inv h2
    cases hy1.det (constP_ev _ _)
    cases hy2.det (numCodeP_ev m)
    obtain ⟨v, rfl, hv⟩ := app_partrec_conv hev
    rwa [← code_injective _ _ ((decodeP_iff _ r).mp hd)] at hv
  · intro h
    exact PRec.c1_ev (PRec.c2_ev (constP_ev _ _) (numCodeP_ev m) (app_partrec h)) (decodeP_ev r)

/-- **Tree calculus computes exactly the partial recursive functions.** Each
partial recursive function on numbers is the numeral graph of a tree that
returns only numerals on numerals, and the numeral graph of each tree is a
partial recursive function. Both are equalities of graphs. -/
theorem church_turing :
    (∀ c : PRec, ∃ t : Tree, (∀ m r, c.Ev [m] r ↔ Eval t (num m) (num r))
      ∧ ∀ m v, Eval t (num m) v → ∃ r, v = num r)
    ∧ (∀ t : Tree, ∃ c : PRec, ∀ m r, c.Ev [m] r ↔ Eval t (num m) (num r)) :=
  ⟨partrec_tree_fn, tree_fn_partrec⟩

/-- The tree of the audit: it returns a fork on every argument, so its
numeral graph is empty, and so is the graph of its program. -/
theorem tree_fn_partrec_fork (m r : Nat) :
    ¬ Eval (fork leaf (fork leaf leaf)) (num m) (num r) := by
  intro h
  have e := h.det (Eval.k _ _)
  cases r <;> cases e

end Tree


/-! ## Partitioned assemblies are projective in the topos -/

namespace Tree
namespace RObj
open Expr

/-- A cover in the topos: every point of the codomain is reached, with a
realizer. -/
def IsCoverR {Y X : RObj} (C : FRel Y X) : Prop :=
  ∃ e, ∀ x a, X.E x x a → ∃ y b, Eval e a b ∧ C.F y x b

/-- **Projectivity.** A morphism from a partitioned assembly into `X` lifts
along any cover of `X`. With `covRel_cover` this says the topos has enough
projectives, and they are the partitioned assemblies. -/
theorem partitioned_projective {Q : Asm} (hQ : Asm.Partitioned Q) {X Y : RObj}
    (C : FRel Y X) (hC : IsCoverR C) (G : FRel (ofAsm Q) X) :
    ∃ H : FRel (ofAsm Q) Y, (comp C H).Equiv G := by
  obtain ⟨eC, hcov⟩ := hC
  obtain ⟨tG, htG⟩ := G.tot
  obtain ⟨eG, hG⟩ := G.strict
  obtain ⟨rG, hrG⟩ := G.rel
  obtain ⟨vG, hvG⟩ := G.sv
  obtain ⟨eCs, hCs⟩ := C.strict
  obtain ⟨rC, hrC⟩ := C.rel
  obtain ⟨vC, hvC⟩ := C.sv
  obtain ⟨sY, hsY⟩ := Y.sym
  obtain ⟨tY, htY⟩ := Y.trans
  -- for each point, a chosen preimage along the cover, with its witnesses
  have key : ∀ q : Q.carrier, ∃ y, ∀ a, Q.real q a →
      ∃ x g p v b u w, Eval tG a g ∧ G.F q x g ∧ Eval eG g (fork p v) ∧ Eval eC v b
        ∧ C.F y x b ∧ Eval eCs b (fork u w) ∧ Y.E y y u := by
    intro q
    obtain ⟨a0, ha0⟩ := Q.inhab q
    obtain ⟨g, x, hg, hGg⟩ := htG q a0 ⟨rfl, ha0⟩
    obtain ⟨p, v, hpv, _, hxx⟩ := hG _ _ g hGg
    obtain ⟨y, b, hb, hCb⟩ := hcov x v hxx
    obtain ⟨u, w, huw, hyy, _⟩ := hCs _ _ b hCb
    refine ⟨y, fun a ha => ?_⟩
    cases hQ q a a0 ha ha0
    exact ⟨x, g, p, v, b, u, w, hg, hGg, hpv, hb, hCb, huw, hyy⟩
  let yq : Q.carrier → Y.carrier := fun q => Classical.choose (key q)
  have hyq : ∀ q a, Q.real q a →
      ∃ x g p v b u w, Eval tG a g ∧ G.F q x g ∧ Eval eG g (fork p v) ∧ Eval eC v b
        ∧ C.F (yq q) x b ∧ Eval eCs b (fork u w) ∧ Y.E (yq q) (yq q) u :=
    fun q => Classical.choose_spec (key q)
  let H : FRel (ofAsm Q) Y :=
    { F := fun q y c => ∃ a k, c = fork a k ∧ Q.real q a ∧ Y.E (yq q) y k
      strict := by
        refine ⟨pairT fstT (compT tY (pairT (compT sY sndT) sndT)), ?_⟩
        rintro q y c ⟨a, k, rfl, ha, hk⟩
        obtain ⟨sk, hsk, hyx⟩ := hsY _ _ k hk
        obtain ⟨v, hv, hyy⟩ := htY _ _ _ sk k hyx hk
        exact ⟨a, v, by ev', ⟨rfl, ha⟩, hyy⟩
      rel := by
        refine ⟨pairT (compT fstT (compT sndT sndT))
          (compT tY (pairT (compT sndT (compT sndT sndT)) (compT fstT sndT))), ?_⟩
        rintro q q' y y' a1 b1 c ⟨rfl, _⟩ hb1 ⟨a, k, rfl, ha, hk⟩
        obtain ⟨k', hk', hyy'⟩ := htY _ _ _ k b1 hk hb1
        exact ⟨fork a k', by ev', a, k', rfl, ha, hyy'⟩
      sv := by
        refine ⟨compT tY (pairT (compT sY (compT sndT fstT)) (compT sndT sndT)), ?_⟩
        rintro q y y' c c' ⟨a, k, rfl, _, hk⟩ ⟨a', k', rfl, _, hk'⟩
        obtain ⟨sk, hsk, hyx⟩ := hsY _ _ k hk
        obtain ⟨d, hd, hyy'⟩ := htY _ _ _ sk k' hyx hk'
        exact ⟨d, by ev', hyy'⟩
      tot := by
        refine ⟨pairT idT (compT fstT (compT eCs (compT eC (compT sndT (compT eG tG))))), ?_⟩
        rintro q a ⟨_, ha⟩
        obtain ⟨x, g, p, v, b, u, w, hg, _, hpv, hb, _, huw, hyy⟩ := hyq q a ha
        exact ⟨fork a u, yq q, by ev', a, u, rfl, ha, hyy⟩ }
  refine ⟨H, ⟨?_, ?_⟩⟩
  · refine ⟨compT rG (pairT (compT fstT fstT) (pairT
      (compT vC (pairT (compT eC (compT sndT (compT eG (compT tG (compT fstT fstT)))))
        (compT rC (pairT (compT sY (compT sndT fstT))
          (pairT (compT sndT (compT eCs sndT)) sndT)))))
      (compT tG (compT fstT fstT)))), ?_⟩
    rintro q x' c ⟨y, i, c', rfl, ⟨a, k, rfl, ha, hk⟩, hc'⟩
    obtain ⟨x, g, p, v, b, u, w, hg, hGg, hpv, hb, hCb, _, _⟩ := hyq q a ha
    obtain ⟨sk, hsk, hyyq⟩ := hsY _ _ k hk
    obtain ⟨u', vx', huv', _, hx'x'⟩ := hCs _ _ c' hc'
    obtain ⟨c'', hc'', hCyq⟩ := hrC _ _ _ _ sk vx' c' hyyq hx'x' hc'
    obtain ⟨e, he, hxx'⟩ := hvC _ _ _ b c'' hCb hCyq
    obtain ⟨d, hd, hGd⟩ := hrG q q x x' a e g ⟨rfl, ha⟩ hxx' hGg
    exact ⟨d, by ev', hGd⟩
  · refine ⟨pairT
      (pairT (compT fstT eG)
        (compT fstT (compT eCs (compT eC (compT sndT (compT eG (compT tG (compT fstT eG))))))))
      (compT rC (pairT
        (compT fstT (compT eCs (compT eC (compT sndT (compT eG (compT tG (compT fstT eG)))))))
        (pairT (compT vG (pairT (compT tG (compT fstT eG)) idT))
          (compT eC (compT sndT (compT eG (compT tG (compT fstT eG)))))))), ?_⟩
    intro q x' g' hg'
    obtain ⟨a, v', hav', ⟨_, ha⟩, _⟩ := hG _ _ g' hg'
    obtain ⟨x, g, p, v, b, u, w, hg, hGg, hpv, hb, hCb, huw, hyy⟩ := hyq q a ha
    obtain ⟨e, he, hxx'⟩ := hvG _ _ _ g g' hGg hg'
    obtain ⟨c', hc', hCyqx'⟩ := hrC _ _ _ _ u e b hyy hxx' hCb
    exact ⟨fork (fork a u) c', by ev', yq q, fork a u, c', rfl, ⟨a, u, rfl, ha, hyy⟩, hCyqx'⟩

end RObj

/-! ## One notion of computable map -/

/-- **Three presentations of the same maps.** A relation between trees is
the graph of a tree exactly when it is the graph of a first-order program, and
exactly when it is the graph of a code in the Kleene algebra. All three are
equalities of graphs; no well-formedness of the program is assumed, since the
universal tree is exact on every code. -/
theorem computable_iff (g : Tree → Tree → Prop) :
    ((∃ t, ∀ v r, g v r ↔ Eval t v r)
      ↔ ∃ (P : List FO) (main : FO), P[1]? = some main ∧ ∀ v r, g v r ↔ Run P [v] main r)
    ∧ ((∃ t, ∀ v r, g v r ↔ Eval t v r) ↔ ∃ p, ∀ v r, g v r ↔ KApp p v r) := by
  obtain ⟨u, hu⟩ := exists_universal
  have ofKApp : ∀ p, (∀ v r, g v r ↔ KApp p v r) → ∃ t, ∀ v r, g v r ↔ Eval t v r := by
    intro p hp
    obtain ⟨m, _, hm⟩ := hu p
    exact ⟨m, fun v r => (hp v r).trans (hm v r)⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht⟩
    exact ⟨progOf t, _, rfl, fun v r => (ht v r).trans (progOf_run_iff t v r).symm⟩
  · rintro ⟨P, main, hP, hrun⟩
    exact ofKApp (encProg P) fun v r => (hrun v r).trans (kapp_encProg_iff hP v r).symm
  · rintro ⟨t, ht⟩
    exact ⟨encProg (progOf t), fun v r => (ht v r).trans (kapp_progOf_iff t v r).symm⟩
  · rintro ⟨p, hp⟩
    exact ofKApp p hp

end Tree


end TreeCalculus
