module

public import ConvexUnfolding.Nets.Body.SizeSplit
public import ConvexUnfolding.Development.RationalHeight

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A linear abstract annotator: annotation exponents bounded by the height of the leaves

Module `ConvexUnfolding.Nets.Heights.LinAnnotate`,
namespace `ConvexUnfolding.SectionI.SizeBounds`.

For a literal circuit `e : Expr` whose constant leaves all have binary height `≤ B`
(`RationalHeight.Height B`), every successful `AnalyticCircuit.annotate e = some a` has
* jet value of height `≤ (absLA e).v.ev B`,
* majorant exponents `≤ (absLA e).m0/m1/m2 .ev B`,
* domain `≤ (absLA e).d.ev B`,

where `absLA e` is a record of linear forms `a·B + b` computed from the *shape* of `e` only
(`Lin`, `LA`, `absLA`, theorem `absLA_sound`). The reciprocal exponent at an inversion is
bounded through the height of the exact jet value at `0`, which the abstract record tracks
(`recip_le_height`); no lower bound on denominators is needed (nonvanishing is part of the
hypothesis `annotate e = some a`).

`facetBound_of_LA`: for a facet `f` of a list `fs` with `checkBody fs = some cert`, if all leaves
of the coordinate, normal and area circuits of `f` have height `≤ B`, then `f` satisfies
`Con.FacetBound ((facetD f).ev B) ((facetE f).ev B)`.

Proved: everything stated. -/

@[expose] public section
namespace ConvexUnfolding.SectionI.SizeBounds

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.DividedDifference ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionC.AnnotatedFiniteFamily ConvexUnfolding.SectionC.LiteralBodyCertificate
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)

/-! ## Linear forms -/

/-- The linear form `a·B + b`. -/
structure Lin where
  a : Nat
  b : Nat
  deriving Repr, DecidableEq

def Lin.ev (B : Nat) (l : Lin) : Nat := l.a*B+l.b
def Lin.sum (l m : Lin) : Lin := ⟨l.a+m.a,l.b+m.b⟩
def Lin.join (l m : Lin) : Lin := ⟨max l.a m.a,max l.b m.b⟩
def Lin.shift (l : Lin) (k : Nat) : Lin := ⟨l.a,l.b+k⟩

theorem ev_sum (B : Nat) (l m : Lin) : (l.sum m).ev B=l.ev B+m.ev B := by
  show (l.a+m.a)*B+(l.b+m.b)=l.a*B+l.b+(m.a*B+m.b)
  rw [Nat.add_mul]; omega

theorem ev_shift (B : Nat) (l : Lin) (k : Nat) : (l.shift k).ev B=l.ev B+k := by
  show l.a*B+(l.b+k)=l.a*B+l.b+k
  omega

theorem max_le_max' {a b c d : Nat} (h1 : a≤c) (h2 : b≤d) : max a b≤max c d :=
  Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),Nat.le_trans h2 (Nat.le_max_right _ _)⟩

theorem ev_join_left (B : Nat) (l m : Lin) : l.ev B≤(l.join m).ev B := by
  unfold Lin.ev Lin.join
  have h1 := Nat.mul_le_mul_right B (Nat.le_max_left l.a m.a)
  have h2 := Nat.le_max_left l.b m.b
  simp only at h1 ⊢
  omega

theorem ev_join_right (B : Nat) (l m : Lin) : m.ev B≤(l.join m).ev B := by
  unfold Lin.ev Lin.join
  have h1 := Nat.mul_le_mul_right B (Nat.le_max_right l.a m.a)
  have h2 := Nat.le_max_right l.b m.b
  simp only at h1 ⊢
  omega

theorem ev_join (B : Nat) (l m : Lin) : max (l.ev B) (m.ev B)≤(l.join m).ev B :=
  Nat.max_le.mpr ⟨ev_join_left B l m,ev_join_right B l m⟩

theorem ev_mono (B B' : Nat) (l : Lin) (h : B≤B') : l.ev B≤l.ev B' := by
  unfold Lin.ev
  have := Nat.mul_le_mul_left l.a h
  omega

/-- Join of a list of linear forms. -/
def joinAll (ls : List Lin) : Lin := ls.foldr Lin.join ⟨0,0⟩

theorem ev_le_joinAll (B : Nat) : ∀ (ls : List Lin) (l : Lin), l∈ls → l.ev B≤(joinAll ls).ev B
  | [], _, h => by cases h
  | m::ms, l, h => by
    simp only [joinAll,List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact ev_join_left B _ _
    · exact Nat.le_trans (ev_le_joinAll B ms l h) (ev_join_right B _ _)

/-! ## Majorant exponent bounds -/

/-- An optional exponent is `none` or at most `n`. -/
def MB (x : Option Nat) (n : Nat) : Prop := ∀ k, x=some k → k≤n

theorem mb_none (n : Nat) : MB none n := fun _ h => by cases h

theorem mb_mono {x : Option Nat} {n n' : Nat} (h : MB x n) (hn : n≤n') : MB x n' :=
  fun k hk => Nat.le_trans (h k hk) hn

theorem mb_some (k n : Nat) (h : k≤n) : MB (some k) n := fun j hj => by cases hj; exact h

theorem mb_esum {a b : Option Nat} {n n' : Nat} (ha : MB a n) (hb : MB b n') :
    MB (esum a b) (max n n'+1) := by
  intro k hk
  cases a with
  | none => simp only [esum] at hk; have := hb k hk; omega
  | some x =>
    cases b with
    | none => simp only [esum] at hk; have := ha k hk; omega
    | some y =>
      simp only [esum,Option.some.injEq] at hk
      have h1 := ha x rfl; have h2 := hb y rfl; omega

theorem mb_eprod {a b : Option Nat} {n n' : Nat} (ha : MB a n) (hb : MB b n') :
    MB (eprod a b) (n+n') := by
  intro k hk
  cases a with
  | none => simp [eprod] at hk
  | some x =>
    cases b with
    | none => simp [eprod] at hk
    | some y =>
      simp only [eprod,Option.pure_def,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at hk
      have h1 := ha x rfl; have h2 := hb y rfl; omega

theorem mb_esum3 {a b c : Option Nat} {n1 n2 n3 : Nat} (ha : MB a n1) (hb : MB b n2) (hc : MB c n3) :
    MB (esum3 a b c) (max (max n1 n2) n3+2) := by
  intro k hk
  cases a with
  | none =>
    simp only [esum3] at hk
    have := mb_esum hb hc k hk; omega
  | some x =>
    cases b with
    | none =>
      simp only [esum3] at hk
      have := mb_esum ha hc k hk; omega
    | some y =>
      cases c with
      | none =>
        simp only [esum3] at hk
        have := mb_esum ha hb k hk; omega
      | some z =>
        simp only [esum3,Option.some.injEq] at hk
        have h1 := ha x rfl; have h2 := hb y rfl; have h3 := hc z rfl; omega

/-! ## Heights, magnitude and reciprocal exponents -/

theorem bitLength_le_of_le (n h : Nat) (hn : n≤2^h) : bitLength n≤h+1 := by
  by_cases h0 : n=0
  · subst h0; simp [bitLength]
  · have hl := bitLength_lower n h0
    have hp : 2^(bitLength n-1)≤2^h := Nat.le_trans hl hn
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hp
    omega

theorem magnitude_le_height (h : Nat) (q : Rat) (hq : Height h q) : MB (magnitudeExponent q) (h+2) := by
  intro k hk
  unfold magnitudeExponent at hk
  split at hk
  · cases hk
  · cases Option.some.inj hk
    have := bitLength_le_of_le _ _ hq.1
    omega

theorem recip_le_height (h : Nat) (q : Rat) (hq : Height h q) : reciprocalExponent q≤h+2 := by
  unfold reciprocalExponent
  have := bitLength_le_of_le _ _ hq.2
  omega

/-- `Height h q` gives the Python bit size `≤ h+1`. -/
theorem ratBits_le_height (h : Nat) (q : Rat) (hq : Height h q) : Con.ratBits q≤h+1 := by
  unfold Con.ratBits
  exact Nat.max_le.mpr ⟨bitLength_le_of_le _ _ hq.1,bitLength_le_of_le _ _ hq.2⟩

theorem height_of_ratBits (q : Rat) : Height (Con.ratBits q) q := by
  unfold Con.ratBits
  refine ⟨Nat.le_trans (bitLength_upper _) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)),
    Nat.le_trans (bitLength_upper _) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))⟩

/-! ## The abstract record and its rules -/

/-- Linear bounds for: jet value height, jet slope height, the three majorant exponents, the domain. -/
structure LA where
  v : Lin
  s : Lin
  m0 : Lin
  m1 : Lin
  m2 : Lin
  d : Lin
  deriving Repr, DecidableEq

def laConst : LA := ⟨⟨1,0⟩,⟨0,0⟩,⟨1,2⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
def laParam : LA := ⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩

def LA.add (A C : LA) : LA :=
  ⟨(A.v.sum C.v).shift 1,(A.s.sum C.s).shift 1,(A.m0.join C.m0).shift 1,(A.m1.join C.m1).shift 1,
    (A.m2.join C.m2).shift 1,A.d.join C.d⟩

def LA.mul (A C : LA) : LA :=
  ⟨A.v.sum C.v,((A.s.sum C.v).sum (A.v.sum C.s)).shift 1,A.m0.sum C.m0,((A.m1.sum C.m0).join (A.m0.sum C.m1)).shift 1,
    (((A.m2.sum C.m0).join ((A.m1.sum C.m1).shift 1)).join (A.m0.sum C.m2)).shift 2,A.d.join C.d⟩

def LA.inv (A : LA) : LA :=
  ⟨A.v,A.s.sum (A.v.sum A.v),A.v.shift 3,A.m1.sum ((A.v.shift 3).sum (A.v.shift 3)),
    ((((A.m1.sum A.m1).sum (((A.v.shift 3).sum (A.v.shift 3)).sum (A.v.shift 3))).shift 1).join
      (A.m2.sum ((A.v.shift 3).sum (A.v.shift 3)))).shift 1,
    A.d.join ((A.v.sum A.m1).shift 4)⟩

/-- The abstract annotation of a circuit: depends only on its shape. -/
def absLA : Expr → LA
  | .const _ => laConst
  | .param => laParam
  | .neg a => absLA a
  | .add a b => (absLA a).add (absLA b)
  | .mul a b => (absLA a).mul (absLA b)
  | .inv a => (absLA a).inv

/-- Every constant leaf has height `≤ B`. -/
def Leaves (B : Nat) : Expr → Prop
  | .const q => Height B q
  | .param => True
  | .neg a => Leaves B a
  | .add a b => Leaves B a ∧ Leaves B b
  | .mul a b => Leaves B a ∧ Leaves B b
  | .inv a => Leaves B a

theorem leaves_mono (B B' : Nat) (h : B≤B') : ∀ e : Expr, Leaves B e → Leaves B' e
  | .const _, hl => height_mono hl h
  | .param, _ => True.intro
  | .neg a, hl => leaves_mono B B' h a hl
  | .add a b, hl => ⟨leaves_mono B B' h a hl.1,leaves_mono B B' h b hl.2⟩
  | .mul a b, hl => ⟨leaves_mono B B' h a hl.1,leaves_mono B B' h b hl.2⟩
  | .inv a, hl => leaves_mono B B' h a hl

/-- `A` covers the concrete annotation `a` at leaf height `B`. -/
def LCov (B : Nat) (A : LA) (a : Annotation) : Prop :=
  Height (A.v.ev B) a.jet.value ∧ Height (A.s.ev B) a.jet.slope ∧ MB a.bounds.value (A.m0.ev B) ∧ MB a.bounds.first (A.m1.ev B) ∧
    MB a.bounds.second (A.m2.ev B) ∧ a.domain≤A.d.ev B

theorem lcov_const (B : Nat) (q : Rat) (hq : Height B q) : LCov B laConst (Annotation.constant q) := by
  refine ⟨?_,?_,?_,mb_none _,mb_none _,Nat.zero_le _⟩
  · show Height (1*B+0) q
    rw [Nat.one_mul,Nat.add_zero]; exact hq
  · show Height (0*B+0) 0
    exact height_mono height_zero (Nat.zero_le _)
  · show MB (magnitudeExponent q) (1*B+2)
    rw [Nat.one_mul]; exact magnitude_le_height B q hq

theorem lcov_param (B : Nat) : LCov B laParam Annotation.parameter := by
  refine ⟨?_,?_,mb_some _ _ (Nat.zero_le _),mb_some _ _ (Nat.zero_le _),mb_none _,Nat.zero_le _⟩
  · show Height (0*B+0) 0
    exact height_mono height_zero (Nat.zero_le _)
  · show Height (0*B+0) 1
    exact height_mono height_one (Nat.zero_le _)

theorem lcov_neg (B : Nat) (A : LA) (a : Annotation) (h : LCov B A a) : LCov B A a.neg :=
  ⟨by show Height _ (-a.jet.value); exact height_neg h.1,by show Height _ (-a.jet.slope); exact height_neg h.2.1,
    h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem lcov_add (B : Nat) (A C : LA) (a c : Annotation) (ha : LCov B A a) (hc : LCov B C c) :
    LCov B (A.add C) (a.add c) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · show Height (((A.v.sum C.v).shift 1).ev B) (a.jet.value+c.jet.value)
    rw [ev_shift,ev_sum]; exact height_add ha.1 hc.1
  · show Height (((A.s.sum C.s).shift 1).ev B) (a.jet.slope+c.jet.slope)
    rw [ev_shift,ev_sum]; exact height_add ha.2.1 hc.2.1
  · show MB (esum a.bounds.value c.bounds.value) (((A.m0.join C.m0).shift 1).ev B)
    rw [ev_shift]; exact mb_mono (mb_esum ha.2.2.1 hc.2.2.1) (Nat.add_le_add_right (ev_join B _ _) 1)
  · show MB (esum a.bounds.first c.bounds.first) (((A.m1.join C.m1).shift 1).ev B)
    rw [ev_shift]; exact mb_mono (mb_esum ha.2.2.2.1 hc.2.2.2.1) (Nat.add_le_add_right (ev_join B _ _) 1)
  · show MB (esum a.bounds.second c.bounds.second) (((A.m2.join C.m2).shift 1).ev B)
    rw [ev_shift]; exact mb_mono (mb_esum ha.2.2.2.2.1 hc.2.2.2.2.1) (Nat.add_le_add_right (ev_join B _ _) 1)
  · show max a.domain c.domain≤(A.d.join C.d).ev B
    exact Nat.le_trans (max_le_max' ha.2.2.2.2.2 hc.2.2.2.2.2) (ev_join B _ _)

theorem lcov_mul (B : Nat) (A C : LA) (a c : Annotation) (ha : LCov B A a) (hc : LCov B C c) :
    LCov B (A.mul C) (a.mul c) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · show Height ((A.v.sum C.v).ev B) (a.jet.value*c.jet.value)
    rw [ev_sum]; exact height_mul ha.1 hc.1
  · show Height ((((A.s.sum C.v).sum (A.v.sum C.s)).shift 1).ev B)
      (a.jet.slope*c.jet.value+a.jet.value*c.jet.slope)
    rw [ev_shift,ev_sum,ev_sum,ev_sum]; exact height_add (height_mul ha.2.1 hc.1) (height_mul ha.1 hc.2.1)
  · show MB (eprod a.bounds.value c.bounds.value) ((A.m0.sum C.m0).ev B)
    rw [ev_sum]; exact mb_eprod ha.2.2.1 hc.2.2.1
  · show MB (esum (eprod a.bounds.first c.bounds.value) (eprod a.bounds.value c.bounds.first))
      ((((A.m1.sum C.m0).join (A.m0.sum C.m1)).shift 1).ev B)
    rw [ev_shift]
    have h := mb_esum (mb_eprod ha.2.2.2.1 hc.2.2.1) (mb_eprod ha.2.2.1 hc.2.2.2.1)
    refine mb_mono h (Nat.add_le_add_right ?_ 1)
    have := ev_join B (A.m1.sum C.m0) (A.m0.sum C.m1)
    rw [ev_sum,ev_sum] at this; exact this
  · show MB (esum3 (eprod a.bounds.second c.bounds.value) (eprod (some 1) (eprod a.bounds.first c.bounds.first))
      (eprod a.bounds.value c.bounds.second))
      (((((A.m2.sum C.m0).join ((A.m1.sum C.m1).shift 1)).join (A.m0.sum C.m2)).shift 2).ev B)
    rw [ev_shift]
    have h := mb_esum3 (mb_eprod ha.2.2.2.2.1 hc.2.2.1)
      (mb_eprod (mb_some 1 1 (Nat.le_refl 1)) (mb_eprod ha.2.2.2.1 hc.2.2.2.1)) (mb_eprod ha.2.2.1 hc.2.2.2.2.1)
    refine mb_mono h (Nat.add_le_add_right ?_ 2)
    have h1 := ev_join B ((A.m2.sum C.m0).join ((A.m1.sum C.m1).shift 1)) (A.m0.sum C.m2)
    have h2 := ev_join B (A.m2.sum C.m0) ((A.m1.sum C.m1).shift 1)
    rw [ev_sum] at h1 h2; rw [ev_shift,ev_sum] at h2
    omega
  · show max a.domain c.domain≤(A.d.join C.d).ev B
    exact Nat.le_trans (max_le_max' ha.2.2.2.2.2 hc.2.2.2.2.2) (ev_join B _ _)

theorem lcov_inv (B : Nat) (A : LA) (a : Annotation) (ha : LCov B A a) : LCov B A.inv a.inv := by
  have hr := recip_le_height _ _ ha.1
  have hm : reciprocalExponent a.jet.value+1≤(A.v.shift 3).ev B := by rw [ev_shift]; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · show Height (A.v.ev B) (1/a.jet.value)
    rw [Rat.div_def,Rat.one_mul]; exact height_inv ha.1
  · show Height ((A.s.sum (A.v.sum A.v)).ev B) (-a.jet.slope/(a.jet.value*a.jet.value))
    rw [ev_sum,ev_sum]; exact height_div (height_neg ha.2.1) (height_mul ha.1 ha.1)
  · exact mb_some _ _ hm
  · show MB (eprod a.bounds.first (some (2*(reciprocalExponent a.jet.value+1))))
      ((A.m1.sum ((A.v.shift 3).sum (A.v.shift 3))).ev B)
    rw [ev_sum,ev_sum]
    exact mb_mono (mb_eprod ha.2.2.2.1 (mb_some _ _ (Nat.le_refl _))) (by omega)
  · show MB (esum (eprod (some 1) (eprod a.bounds.first (eprod a.bounds.first
        (some (3*(reciprocalExponent a.jet.value+1))))))
        (eprod a.bounds.second (some (2*(reciprocalExponent a.jet.value+1)))))
      ((((((A.m1.sum A.m1).sum (((A.v.shift 3).sum (A.v.shift 3)).sum (A.v.shift 3))).shift 1).join
        (A.m2.sum ((A.v.shift 3).sum (A.v.shift 3)))).shift 1).ev B)
    rw [ev_shift]
    have h := mb_esum (mb_eprod (mb_some 1 1 (Nat.le_refl 1)) (mb_eprod ha.2.2.2.1 (mb_eprod ha.2.2.2.1
      (mb_some _ _ (Nat.le_refl (3*(reciprocalExponent a.jet.value+1)))))))
      (mb_eprod ha.2.2.2.2.1 (mb_some _ _ (Nat.le_refl (2*(reciprocalExponent a.jet.value+1)))))
    refine mb_mono h (Nat.add_le_add_right ?_ 1)
    have hj := ev_join B (((A.m1.sum A.m1).sum (((A.v.shift 3).sum (A.v.shift 3)).sum (A.v.shift 3))).shift 1)
      (A.m2.sum ((A.v.shift 3).sum (A.v.shift 3)))
    simp only [ev_shift,ev_sum] at hj hm
    omega
  · show signDomain a≤(A.d.join ((A.v.sum A.m1).shift 4)).ev B
    have hj := ev_join B A.d ((A.v.sum A.m1).shift 4)
    rw [ev_shift,ev_sum] at hj
    have hd := ha.2.2.2.2.2
    unfold signDomain
    cases hf : a.bounds.first with
    | none => simp only; omega
    | some k =>
      simp only
      have := ha.2.2.2.1 k hf
      omega

theorem annotate_inv_eq (e : Expr) (x : Annotation) (h : annotate (.inv e)=some x) :
    ∃ r, annotate e=some r ∧ x=r.inv := by
  unfold annotate at h
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  · exact ⟨r,hr,(Option.some.inj h).symm⟩

/-- **Soundness of the linear abstract annotator.** -/
theorem absLA_sound (B : Nat) : ∀ (e : Expr) (a : Annotation), Leaves B e → annotate e=some a →
    LCov B (absLA e) a
  | .const q, a, hl, ha => by
    cases Option.some.inj ha; exact lcov_const B q hl
  | .param, a, _, ha => by
    cases Option.some.inj ha; exact lcov_param B
  | .neg e, a, hl, ha => by
    unfold annotate at ha
    obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp ha
    cases Option.some.inj he
    exact lcov_neg B _ _ (absLA_sound B e r hl hr)
  | .add e f, a, hl, ha => by
    unfold annotate at ha
    obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨s,hs,he⟩ := Option.bind_eq_some_iff.mp he
    cases Option.some.inj he
    exact lcov_add B _ _ _ _ (absLA_sound B e r hl.1 hr) (absLA_sound B f s hl.2 hs)
  | .mul e f, a, hl, ha => by
    unfold annotate at ha
    obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨s,hs,he⟩ := Option.bind_eq_some_iff.mp he
    cases Option.some.inj he
    exact lcov_mul B _ _ _ _ (absLA_sound B e r hl.1 hr) (absLA_sound B f s hl.2 hs)
  | .inv e, a, hl, ha => by
    obtain ⟨r,hr,rfl⟩ := annotate_inv_eq e a ha
    exact lcov_inv B _ _ (absLA_sound B e r hl hr)

/-- Abstract sign domain. -/
def sdLA (A : LA) : Lin := A.d.join ((A.v.sum A.m1).shift 4)

theorem signDomain_le (B : Nat) (A : LA) (a : Annotation) (h : LCov B A a) :
    signDomain a≤(sdLA A).ev B := by
  have hr := recip_le_height _ _ h.1
  have hj := ev_join B A.d ((A.v.sum A.m1).shift 4)
  rw [ev_shift,ev_sum] at hj
  have hd := h.2.2.2.2.2
  unfold sdLA signDomain
  cases hf : a.bounds.first with
  | none => simp only; omega
  | some k =>
    simp only
    have := h.2.2.2.1 k hf
    omega

/-! ## Per-facet bounds -/

def coordExprs (f : EFacet) : List Expr :=
  [f.p0.x,f.p0.y,f.p0.z,f.p1.x,f.p1.y,f.p1.z,f.p2.x,f.p2.y,f.p2.z]

def normalExprs (f : EFacet) : List Expr := [f.normal.x,f.normal.y,f.normal.z]

/-- Domain bound of a facet: coordinates, normals, and the two sign conditions. -/
def facetD (f : EFacet) : Lin :=
  joinAll ((coordExprs f).map (fun e => (absLA e).d)++(normalExprs f).map (fun e => (absLA e).d)++
    [sdLA (absLA (physicalArea f)),sdLA (absLA f.normal.z)])

/-- Error (second exponent) bound of a facet. -/
def facetE (f : EFacet) : Lin := joinAll ((coordExprs f).map (fun e => (absLA e).m2))

/-- All leaves of all certificate circuits of `f` have height `≤ B`. -/
def LeavesF (B : Nat) (f : EFacet) : Prop :=
  (∀ e, e∈coordExprs f → Leaves B e) ∧ (∀ e, e∈normalExprs f → Leaves B e) ∧ Leaves B (physicalArea f)

theorem coordRec_circuit (e : Expr) : (coordinateRecord e).circuit=e := rfl

theorem mem_coordinates_single (f : EFacet) (c : Coordinate) (h : c∈coordinates [f]) :
    c.circuit∈coordExprs f ∧ c=coordinateRecord c.circuit := by
  simp only [coordinates,List.flatMap_cons,List.flatMap_nil,List.append_nil,pointCoordinates,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
  simp only [coordExprs,List.mem_cons,List.not_mem_nil,or_false]
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by simp only [coordRec_circuit,true_or,or_true],rfl⟩

theorem mem_coordinates_of (fs : List EFacet) (f : EFacet) (hf : f∈fs) (c : Coordinate)
    (h : c∈coordinates [f]) : c∈coordinates fs := by
  unfold coordinates
  exact List.mem_flatMap.mpr ⟨f,hf,by simpa [coordinates] using h⟩

theorem mem_normals_of (fs : List EFacet) (f : EFacet) (hf : f∈fs) (e : Expr)
    (h : e∈normals [f]) : e∈normals fs ∧ e∈normalExprs f := by
  refine ⟨List.mem_flatMap.mpr ⟨f,hf,by simpa [normals] using h⟩,?_⟩
  simpa [normals,normalExprs] using h

theorem mem_signs_of (fs : List EFacet) (f : EFacet) (hf : f∈fs) (s : SignCondition)
    (h : s∈signs [f]) : s∈signs fs ∧ (s.circuit=physicalArea f ∨ s.circuit=f.normal.z) := by
  refine ⟨List.mem_flatMap.mpr ⟨f,hf,by simpa [signs] using h⟩,?_⟩
  simp only [signs,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,
    List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Facet bound from leaf heights.** -/
theorem facetBound_of_LA (fs : List EFacet) (cert : Certificate) (hc : checkBody fs=some cert)
    (f : EFacet) (hf : f∈fs) (B : Nat) (hl : LeavesF B f) :
    Con.FacetBound ((facetD f).ev B) ((facetE f).ev B) f := by
  unfold checkBody at hc
  obtain ⟨cc,hcc,hrest⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨nd,hnd,hrest⟩ := Option.bind_eq_some_iff.mp hrest
  obtain ⟨sd,hsd,_⟩ := Option.bind_eq_some_iff.mp hrest
  refine ⟨fun c hcm => ?_,fun e hem => ?_,fun s hsm => ?_⟩
  · obtain ⟨a,ha,hv,hs,_,_⟩ := checkCoordinates_entries _ cc hcc c (mem_coordinates_of fs f hf c hcm)
    obtain ⟨hce,_⟩ := mem_coordinates_single f c hcm
    have hcov := absLA_sound B c.circuit a (hl.1 _ hce) ha
    refine ⟨a,?_,?_,?_⟩
    · unfold checkCoordinate
      simp [ha,hv,hs]
    · refine Nat.le_trans hcov.2.2.2.2.2 (Nat.le_trans ?_ (ev_le_joinAll B _ _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map_of_mem (f := fun e => (absLA e).d) hce)))))
      exact Nat.le_refl _
    · unfold secondExponent
      cases h2 : a.bounds.second with
      | none => exact Nat.zero_le _
      | some k =>
        simp only [Option.getD_some]
        exact Nat.le_trans (hcov.2.2.2.2.1 k h2)
          (ev_le_joinAll B _ _ (List.mem_map_of_mem (f := fun e => (absLA e).m2) hce))
  · obtain ⟨hmem,hne⟩ := mem_normals_of fs f hf e hem
    obtain ⟨a,ha,_⟩ := checkDomains_entries _ nd hnd e hmem
    have hcov := absLA_sound B e a (hl.2.1 e hne) ha
    exact ⟨a,ha,Nat.le_trans hcov.2.2.2.2.2 (ev_le_joinAll B _ _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (f := fun e => (absLA e).d) hne))))⟩
  · obtain ⟨hmem,hsc⟩ := mem_signs_of fs f hf s hsm
    obtain ⟨a,ha,hcond,_⟩ := checkSigns_entries _ sd hsd s hmem
    have hchk : checkSign s=some a := by
      unfold checkSign
      simp only [ha,Option.bind_eq_bind,Option.bind_some]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    refine ⟨a,hchk,?_⟩
    rcases hsc with he|he
    · rw [he] at ha
      have hcov := absLA_sound B _ a hl.2.2 ha
      exact Nat.le_trans (signDomain_le B _ a hcov) (ev_le_joinAll B _ _ (List.mem_append_right _
        (List.mem_cons_self)))
    · rw [he] at ha
      have hcov := absLA_sound B _ a (hl.2.1 _ (by simp [normalExprs])) ha
      exact Nat.le_trans (signDomain_le B _ a hcov) (ev_le_joinAll B _ _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self)))

/-! ## Register-level bounds (every subcircuit; for REG2's `NodesFit0` / `AnnFit`) -/

/-- Values at `u = 0` follow the same height rules (no annotation needed; `1/0 = 0`). -/
theorem absLA_value0 (B : Nat) : ∀ e : Expr, Leaves B e →
    Height ((absLA e).v.ev B) (PointwiseEvaluation.value 0 e)
  | .const q, hl => by
    show Height (1*B+0) q
    rw [Nat.one_mul,Nat.add_zero]; exact hl
  | .param, _ => by
    show Height (0*B+0) 0
    exact height_mono height_zero (Nat.zero_le _)
  | .neg e, hl => by
    show Height _ (-PointwiseEvaluation.value 0 e)
    exact height_neg (absLA_value0 B e hl)
  | .add e f, hl => by
    show Height ((((absLA e).v.sum (absLA f).v).shift 1).ev B)
      (PointwiseEvaluation.value 0 e+PointwiseEvaluation.value 0 f)
    rw [ev_shift,ev_sum]; exact height_add (absLA_value0 B e hl.1) (absLA_value0 B f hl.2)
  | .mul e f, hl => by
    show Height (((absLA e).v.sum (absLA f).v).ev B)
      (PointwiseEvaluation.value 0 e*PointwiseEvaluation.value 0 f)
    rw [ev_sum]; exact height_mul (absLA_value0 B e hl.1) (absLA_value0 B f hl.2)
  | .inv e, hl => by
    show Height ((absLA e).v.ev B) (1/PointwiseEvaluation.value 0 e)
    rw [Rat.div_def,Rat.one_mul]; exact height_inv (absLA_value0 B e hl)

/-- All subcircuits (with repetition). -/
def subs : Expr → List Expr
  | .const q => [.const q]
  | .param => [.param]
  | .neg a => .neg a::subs a
  | .add a b => .add a b::(subs a++subs b)
  | .mul a b => .mul a b::(subs a++subs b)
  | .inv a => .inv a::subs a

theorem leaves_subs (B : Nat) : ∀ (e : Expr), Leaves B e → ∀ t, t∈subs e → Leaves B t
  | .const q, hl, t, ht => by simp only [subs,List.mem_singleton] at ht; subst ht; exact hl
  | .param, _, t, ht => by simp only [subs,List.mem_singleton] at ht; subst ht; exact True.intro
  | .neg a, hl, t, ht => by
    simp only [subs,List.mem_cons] at ht
    rcases ht with rfl|ht
    · exact hl
    · exact leaves_subs B a hl t ht
  | .add a b, hl, t, ht => by
    simp only [subs,List.mem_cons,List.mem_append] at ht
    rcases ht with rfl|ht|ht
    · exact hl
    · exact leaves_subs B a hl.1 t ht
    · exact leaves_subs B b hl.2 t ht
  | .mul a b, hl, t, ht => by
    simp only [subs,List.mem_cons,List.mem_append] at ht
    rcases ht with rfl|ht|ht
    · exact hl
    · exact leaves_subs B a hl.1 t ht
    · exact leaves_subs B b hl.2 t ht
  | .inv a, hl, t, ht => by
    simp only [subs,List.mem_cons] at ht
    rcases ht with rfl|ht
    · exact hl
    · exact leaves_subs B a hl t ht

/-- One linear form bounding every entry of one abstract record. -/
def laAll (A : LA) : Lin := joinAll [A.v,A.s,A.m0,A.m1,A.m2,A.d]

/-- One linear form bounding every entry of every subcircuit of `e`. -/
def allLA (e : Expr) : Lin := joinAll ((subs e).map fun t => laAll (absLA t))

/-- The certificate circuits of a facet. -/
def certExprs (f : EFacet) : List Expr := coordExprs f++normalExprs f++[physicalArea f]

/-- One linear form for every register of every certificate circuit of a facet. -/
def regLA (f : EFacet) : Lin := joinAll ((certExprs f).map allLA)

/-- Size bound of one annotation: value and slope heights, majorant exponents, domain. -/
def AnnBound (K : Nat) (a : Annotation) : Prop :=
  Height K a.jet.value ∧ Height K a.jet.slope ∧ MB a.bounds.value K ∧ MB a.bounds.first K ∧
    MB a.bounds.second K ∧ a.domain≤K

theorem leavesF_cert (B : Nat) (f : EFacet) (hl : LeavesF B f) : ∀ e, e∈certExprs f → Leaves B e := by
  intro e he
  simp only [certExprs,List.mem_append,List.mem_singleton] at he
  rcases he with (he|he)|rfl
  · exact hl.1 e he
  · exact hl.2.1 e he
  · exact hl.2.2

/-- **Register bound**: every subcircuit `t` of every certificate circuit of `f` has value at `0` of
height `≤ (regLA f).ev B`, and every successful annotation of `t` satisfies `AnnBound ((regLA f).ev B)`. -/
theorem register_bound (B : Nat) (f : EFacet) (hl : LeavesF B f) :
    ∀ e, e∈certExprs f → ∀ t, t∈subs e →
      Height ((regLA f).ev B) (PointwiseEvaluation.value 0 t) ∧
      ∀ a, annotate t=some a → AnnBound ((regLA f).ev B) a := by
  intro e he t ht
  have hle := leavesF_cert B f hl e he
  have hlt := leaves_subs B e hle t ht
  have h1 : (laAll (absLA t)).ev B≤(allLA e).ev B :=
    ev_le_joinAll B _ _ (List.mem_map_of_mem (f := fun t => laAll (absLA t)) ht)
  have h2 : (allLA e).ev B≤(regLA f).ev B := ev_le_joinAll B _ _ (List.mem_map_of_mem (f := allLA) he)
  have hk : ∀ l, l∈[(absLA t).v,(absLA t).s,(absLA t).m0,(absLA t).m1,(absLA t).m2,(absLA t).d] →
      l.ev B≤(regLA f).ev B := fun l hl' => Nat.le_trans (Nat.le_trans (ev_le_joinAll B _ _ hl') h1) h2
  refine ⟨height_mono (absLA_value0 B t hlt) (hk _ (by simp)),fun a ha => ?_⟩
  have hc := absLA_sound B t a hlt ha
  exact ⟨height_mono hc.1 (hk _ (by simp)),height_mono hc.2.1 (hk _ (by simp)),
    mb_mono hc.2.2.1 (hk _ (by simp)),mb_mono hc.2.2.2.1 (hk _ (by simp)),
    mb_mono hc.2.2.2.2.1 (hk _ (by simp)),Nat.le_trans hc.2.2.2.2.2 (hk _ (by simp))⟩

/-! ## Shape erasure (to evaluate `regLA` on symbolic facets) -/

/-- Replace every constant by `0`: the shape of a circuit. -/
def erase : Expr → Expr
  | .const _ => .const 0
  | .param => .param
  | .neg a => .neg (erase a)
  | .add a b => .add (erase a) (erase b)
  | .mul a b => .mul (erase a) (erase b)
  | .inv a => .inv (erase a)

theorem absLA_erase : ∀ e : Expr, absLA (erase e)=absLA e
  | .const _ => rfl
  | .param => rfl
  | .neg a => absLA_erase a
  | .add a b => by show (absLA (erase a)).add (absLA (erase b))=_; rw [absLA_erase a,absLA_erase b]; rfl
  | .mul a b => by show (absLA (erase a)).mul (absLA (erase b))=_; rw [absLA_erase a,absLA_erase b]; rfl
  | .inv a => by show (absLA (erase a)).inv=_; rw [absLA_erase a]; rfl

theorem subs_erase : ∀ e : Expr, subs (erase e)=(subs e).map erase
  | .const _ => rfl
  | .param => rfl
  | .neg a => by show _::subs (erase a)=_; rw [subs_erase a]; rfl
  | .add a b => by
    show _::(subs (erase a)++subs (erase b))=List.map erase (_::(subs a++subs b))
    rw [subs_erase a,subs_erase b,List.map_cons,List.map_append]; rfl
  | .mul a b => by
    show _::(subs (erase a)++subs (erase b))=List.map erase (_::(subs a++subs b))
    rw [subs_erase a,subs_erase b,List.map_cons,List.map_append]; rfl
  | .inv a => by show _::subs (erase a)=_; rw [subs_erase a]; rfl

theorem allLA_erase (e : Expr) : allLA (erase e)=allLA e := by
  unfold allLA
  rw [subs_erase,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  show laAll (absLA (erase t))=laAll (absLA t)
  rw [absLA_erase]

/-- `regLA` through erased certificate circuits. -/
theorem regLA_erase (f : EFacet) : regLA f=joinAll (((certExprs f).map erase).map allLA) := by
  unfold regLA
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  exact (allLA_erase e).symm

end ConvexUnfolding.SectionI.SizeBounds
