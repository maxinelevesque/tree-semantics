/-
# Confluence of linear tree calculus V5

Parallel reduction `Par` contracts a set of redexes together with reductions
inside their retained pattern arguments. `cd` is complete development.
**`par_cd`** proves the triangle property: every parallel reduct of a term
parallel-reduces to its complete development. **`par_diamond`** follows.
**`red_confluent`** proves confluence for the contextual one-step closure
`Red`, and **`normal_unique`** gives uniqueness of normal forms.

This is the Tait–Martin-Löf method used in `TreeCalculus/Algebra.lean`,
carried out independently for the nine [disp] LTC rules (`disp-ic.md` §3.1,
disp commit `26e2509`). Shape inversion handles disjoint root patterns;
all nested contractions occur inside pattern variables.

Not proved here. This proves confluence of closed term rewriting, not
normalization, a normalizing strategy, or confluence of an interaction-net
encoding. It makes no claim that unrestricted reduction lengths are equal.
-/
import TreeCalculus.LtcCore

namespace TreeCalculus.Ltc
open _root_.TreeCalculus.Ltc.Tm

/-- Parallel contraction, allowing simultaneous reductions in retained arguments.
The dropped K argument is arbitrary and need not be reduced. -/
inductive Par : Tm → Tm → Prop where
  | leaf : Par L L
  | app {f f' a a'} : Par f f' → Par a a' → Par (f ∙ a) (f' ∙ a')
  | i {x x'} : Par x x' → Par (L ∙ L ∙ L ∙ x) x'
  | k {q q'} (x) : Par q q' → Par (L ∙ L ∙ (L ∙ q) ∙ x) q'
  | c {q q' r r' x x'} : Par q q' → Par r r' → Par x x' →
      Par (L ∙ L ∙ (L ∙ q ∙ r) ∙ x) (q' ∙ x' ∙ r')
  | w {b b' x x'} : Par b b' → Par x x' →
      Par (L ∙ (L ∙ L) ∙ b ∙ x) (b' ∙ x' ∙ x')
  | b {f f' b b' x x'} : Par f f' → Par b b' → Par x x' →
      Par (L ∙ (L ∙ (L ∙ f)) ∙ b ∙ x) (f' ∙ (b' ∙ x'))
  | bp {f f' g g' b b' x x'} : Par f f' → Par g g' → Par b b' → Par x x' →
      Par (L ∙ (L ∙ (L ∙ f ∙ g)) ∙ b ∙ x) (f' ∙ (g' ∙ (b' ∙ x')))
  | tl {c c' d d' b b'} : Par c c' → Par d d' → Par b b' →
      Par (L ∙ (L ∙ c ∙ d) ∙ b ∙ L) (c' ∙ d' ∙ b')
  | ts {c c' d d' b b' u u'} : Par c c' → Par d d' → Par b b' → Par u u' →
      Par (L ∙ (L ∙ c ∙ d) ∙ b ∙ (L ∙ u)) (d' ∙ c' ∙ b' ∙ u')
  | tf {c c' d d' b b' u u' v v'} :
      Par c c' → Par d d' → Par b b' → Par u u' → Par v v' →
      Par (L ∙ (L ∙ c ∙ d) ∙ b ∙ (L ∙ u ∙ v)) (b' ∙ c' ∙ d' ∙ u' ∙ v')

theorem Par.refl : ∀ t : Tm, Par t t
  | L => .leaf
  | f ∙ a => .app (Par.refl f) (Par.refl a)

/-- Complete development contracts all original redexes, including their arguments. -/
def cd : Tm → Tm
  | L => L
  | L ∙ L ∙ L ∙ x => cd x
  | L ∙ L ∙ (L ∙ q) ∙ _ => cd q
  | L ∙ L ∙ (L ∙ q ∙ r) ∙ x => cd q ∙ cd x ∙ cd r
  | L ∙ (L ∙ L) ∙ b ∙ x => cd b ∙ cd x ∙ cd x
  | L ∙ (L ∙ (L ∙ f)) ∙ b ∙ x => cd f ∙ (cd b ∙ cd x)
  | L ∙ (L ∙ (L ∙ f ∙ g)) ∙ b ∙ x => cd f ∙ (cd g ∙ (cd b ∙ cd x))
  | L ∙ (L ∙ c ∙ d) ∙ b ∙ L => cd c ∙ cd d ∙ cd b
  | L ∙ (L ∙ c ∙ d) ∙ b ∙ (L ∙ u) => cd d ∙ cd c ∙ cd b ∙ cd u
  | L ∙ (L ∙ c ∙ d) ∙ b ∙ (L ∙ u ∙ v) => cd b ∙ cd c ∙ cd d ∙ cd u ∙ cd v
  | f ∙ a => cd f ∙ cd a

theorem par_L {t} (h : Par L t) : t = L := by cases h; rfl

theorem par_L1 {a t} (h : Par (L ∙ a) t) :
    ∃ a', t = L ∙ a' ∧ Par a a' := by
  cases h with
  | app hf ha => cases hf; exact ⟨_, rfl, ha⟩

theorem par_L2 {a b t} (h : Par (L ∙ a ∙ b) t) :
    ∃ a' b', t = L ∙ a' ∙ b' ∧ Par a a' ∧ Par b b' := by
  cases h with
  | app hf hb =>
    obtain ⟨a', rfl, ha⟩ := par_L1 hf
    exact ⟨_, _, rfl, ha, hb⟩

/-- Triangle property of parallel reduction. -/
theorem par_cd : ∀ t t', Par t t' → Par t' (cd t) := by
  intro t
  induction t using cd.induct with
  | case1 => intro t' h; cases h; exact .leaf
  | case2 x ihx =>
    intro t' h
    rw [cd.eq_2]
    cases h with
    | app hf hx =>
      obtain ⟨p, b, rfl, hp, hb⟩ := par_L2 hf
      cases par_L hp
      cases par_L hb
      exact .i (ihx _ hx)
    | i hx => exact ihx _ hx
  | case3 q x ihq =>
    intro t' h
    rw [cd.eq_3]
    cases h with
    | app hf hx =>
      obtain ⟨p, b, rfl, hp, hb⟩ := par_L2 hf
      cases par_L hp
      obtain ⟨q', rfl, hq⟩ := par_L1 hb
      exact .k _ (ihq _ hq)
    | k _ hq => exact ihq _ hq
  | case4 q r x ihq ihx ihr =>
    intro t' h
    rw [cd.eq_4]
    cases h with
    | app hf hx =>
      obtain ⟨p, b, rfl, hp, hb⟩ := par_L2 hf
      cases par_L hp
      obtain ⟨q', r', rfl, hq, hr⟩ := par_L2 hb
      exact .c (ihq _ hq) (ihr _ hr) (ihx _ hx)
    | c hq hr hx => exact .app (.app (ihq _ hq) (ihx _ hx)) (ihr _ hr)
  | case5 b x ihb ihx =>
    intro t' h
    rw [cd.eq_5]
    cases h with
    | app hf hx =>
      obtain ⟨p, b', rfl, hp, hb⟩ := par_L2 hf
      obtain ⟨p', rfl, hp'⟩ := par_L1 hp
      cases par_L hp'
      exact .w (ihb _ hb) (ihx _ hx)
    | w hb hx => exact .app (.app (ihb _ hb) (ihx _ hx)) (ihx _ hx)
  | case6 f b x ihf ihb ihx =>
    intro t' h
    rw [cd.eq_6]
    cases h with
    | app hf hx =>
      obtain ⟨p, b', rfl, hp, hb⟩ := par_L2 hf
      obtain ⟨p', rfl, hp'⟩ := par_L1 hp
      obtain ⟨f', rfl, hff⟩ := par_L1 hp'
      exact .b (ihf _ hff) (ihb _ hb) (ihx _ hx)
    | b hf hb hx => exact .app (ihf _ hf) (.app (ihb _ hb) (ihx _ hx))
  | case7 f g b x ihf ihg ihb ihx =>
    intro t' h
    rw [cd.eq_7]
    cases h with
    | app hf hx =>
      obtain ⟨p, b', rfl, hp, hb⟩ := par_L2 hf
      obtain ⟨p', rfl, hp'⟩ := par_L1 hp
      obtain ⟨f', g', rfl, hff, hg⟩ := par_L2 hp'
      exact .bp (ihf _ hff) (ihg _ hg) (ihb _ hb) (ihx _ hx)
    | bp hf hg hb hx =>
      exact .app (ihf _ hf) (.app (ihg _ hg) (.app (ihb _ hb) (ihx _ hx)))
  | case8 c d b ihc ihd ihb =>
    intro t' h
    rw [cd.eq_8]
    cases h with
    | app hf hx =>
      cases par_L hx
      obtain ⟨p, b', rfl, hp, hb⟩ := par_L2 hf
      obtain ⟨c', d', rfl, hc, hd⟩ := par_L2 hp
      exact .tl (ihc _ hc) (ihd _ hd) (ihb _ hb)
    | tl hc hd hb => exact .app (.app (ihc _ hc) (ihd _ hd)) (ihb _ hb)
  | case9 c d b u ihd ihc ihb ihu =>
    intro t' h
    rw [cd.eq_9]
    cases h with
    | app hf hx =>
      obtain ⟨u', rfl, hu⟩ := par_L1 hx
      obtain ⟨p, b', rfl, hp, hb⟩ := par_L2 hf
      obtain ⟨c', d', rfl, hc, hd⟩ := par_L2 hp
      exact .ts (ihc _ hc) (ihd _ hd) (ihb _ hb) (ihu _ hu)
    | ts hc hd hb hu =>
      exact .app (.app (.app (ihd _ hd) (ihc _ hc)) (ihb _ hb)) (ihu _ hu)
  | case10 c d b u v ihb ihc ihd ihu ihv =>
    intro t' h
    rw [cd.eq_10]
    cases h with
    | app hf hx =>
      obtain ⟨u', v', rfl, hu, hv⟩ := par_L2 hx
      obtain ⟨p, b', rfl, hp, hb⟩ := par_L2 hf
      obtain ⟨c', d', rfl, hc, hd⟩ := par_L2 hp
      exact .tf (ihc _ hc) (ihd _ hd) (ihb _ hb) (ihu _ hu) (ihv _ hv)
    | tf hc hd hb hu hv =>
      exact .app (.app (.app (.app (ihb _ hb) (ihc _ hc)) (ihd _ hd))
        (ihu _ hu)) (ihv _ hv)
  | case11 f a h1 h2 h3 h4 h5 h6 h7 h8 h9 ihf iha =>
    intro t' h
    rw [cd.eq_11 f a h1 h2 h3 h4 h5 h6 h7 h8 h9]
    cases h with
    | app hf ha => exact .app (ihf _ hf) (iha _ ha)
    | i _ => exact (h1 rfl).elim
    | k _ _ => exact (h2 _ rfl).elim
    | c _ _ _ => exact (h3 _ _ rfl).elim
    | w _ _ => exact (h4 _ rfl).elim
    | b _ _ _ => exact (h5 _ _ rfl).elim
    | bp _ _ _ _ => exact (h6 _ _ _ rfl).elim
    | tl _ _ _ => exact (h7 _ _ _ rfl rfl).elim
    | ts _ _ _ _ => exact (h8 _ _ _ _ rfl rfl).elim
    | tf _ _ _ _ _ => exact (h9 _ _ _ _ _ rfl rfl).elim

/-- Diamond property of parallel reduction. -/
theorem par_diamond {t a b : Tm} (ha : Par t a) (hb : Par t b) :
    ∃ c, Par a c ∧ Par b c :=
  ⟨cd t, par_cd _ _ ha, par_cd _ _ hb⟩

theorem Root.par {s t r c d} (h : Root s t r c d) : Par s t := by
  cases h with
  | i x => exact .i (.refl _)
  | k q x => exact .k _ (.refl _)
  | c q r x => exact .c (.refl _) (.refl _) (.refl _)
  | w b x => exact .w (.refl _) (.refl _)
  | b f b x => exact .b (.refl _) (.refl _) (.refl _)
  | bp f g b x => exact .bp (.refl _) (.refl _) (.refl _) (.refl _)
  | tl c d b => exact .tl (.refl _) (.refl _) (.refl _)
  | ts c d b u => exact .ts (.refl _) (.refl _) (.refl _) (.refl _)
  | tf c d b u v => exact .tf (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)

theorem Step.par {s t r c d} (h : Step s t r c d) : Par s t := by
  induction h with
  | root hr => exact hr.par
  | appL a hs ih => exact .app ih (.refl _)
  | appR f hs ih => exact .app (.refl _) ih

/-- A parallel step can be serialized into contextual single steps. -/
theorem Par.red {s t} (h : Par s t) : Red s t := by
  induction h with
  | leaf => exact .refl _
  | app hf ha ihf iha => exact ihf.app iha
  | i hx ihx => exact (Red.single (.root (.i _))).trans ihx
  | k x hq ihq => exact (Red.single (.root (.k _ _))).trans ihq
  | c hq hr hx ihq ihr ihx =>
    exact (Red.single (.root (.c _ _ _))).trans ((ihq.app ihx).app ihr)
  | w hb hx ihb ihx =>
    exact (Red.single (.root (.w _ _))).trans ((ihb.app ihx).app ihx)
  | b hf hb hx ihf ihb ihx =>
    exact (Red.single (.root (.b _ _ _))).trans (ihf.app (ihb.app ihx))
  | bp hf hg hb hx ihf ihg ihb ihx =>
    exact (Red.single (.root (.bp _ _ _ _))).trans (ihf.app (ihg.app (ihb.app ihx)))
  | tl hc hd hb ihc ihd ihb =>
    exact (Red.single (.root (.tl _ _ _))).trans ((ihc.app ihd).app ihb)
  | ts hc hd hb hu ihc ihd ihb ihu =>
    exact (Red.single (.root (.ts _ _ _ _))).trans (((ihd.app ihc).app ihb).app ihu)
  | tf hc hd hb hu hv ihc ihd ihb ihu ihv =>
    exact (Red.single (.root (.tf _ _ _ _ _))).trans
      ((((ihb.app ihc).app ihd).app ihu).app ihv)

theorem red_strip {a b c} (hab : Par a b) (hac : Red a c) :
    ∃ d, Red b d ∧ Par c d := by
  induction hac with
  | refl => exact ⟨b, .refl _, hab⟩
  | tail _ hs ih =>
    obtain ⟨d, hbd, hd⟩ := ih
    obtain ⟨e, hde, hce⟩ := par_diamond hd hs.par
    exact ⟨e, hbd.trans hde.red, hce⟩

/-- Confluence of finite contextual reduction. -/
theorem red_confluent {a b c : Tm} (hab : Red a b) (hac : Red a c) :
    ∃ d, Red b d ∧ Red c d := by
  induction hab generalizing c with
  | refl => exact ⟨c, hac, .refl _⟩
  | tail _ hs ih =>
    obtain ⟨d, hbd, hcd⟩ := ih hac
    obtain ⟨e, hbe, hde⟩ := red_strip hs.par hbd
    exact ⟨e, hbe, hcd.trans hde.red⟩

/-- Two normal forms reached from one term are equal. -/
theorem normal_unique {s a b : Tm} (ha : Red s a) (hb : Red s b)
    (hna : Normal a) (hnb : Normal b) : a = b := by
  obtain ⟨c, hac, hbc⟩ := red_confluent ha hb
  exact (hna.red_eq hac).symm.trans (hnb.red_eq hbc)

end TreeCalculus.Ltc
