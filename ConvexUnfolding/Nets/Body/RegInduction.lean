module

public import ConvexUnfolding.Nets.Body.MacroHeights
public import ConvexUnfolding.Nets.Heights.CoeffHeight
public import ConvexUnfolding.Nets.Heights.Schedule

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Every register of every reference-order fixed facet: annotation and height bounds

Module `ConvexUnfolding.Nets.Body.RegInduction`, namespace
`ConvexUnfolding.SectionI.Con`.

* `reliefH N T m = 105511 + 16·bitLength T + 4·bitLength (N+1) + 136·m`; **`relief_height`**:
  `Height (reliefH N T m) (relief N T (1/2^m) k)` for `T ≥ 1` (all `k`).
* `FInv U Xd B u f := BInv U Xd f ∧` every subexpression of every coordinate circuit is `UBP U` and
  `HP u B`. **`birth_step_full`**: one birth maps `FInv U Xd B u` to
  `FInv (ustep U R) (Xd·Xb) (hstepB B W) u` (`Height W u`), with
  `ustep U R = stepU U R + U`, `hstepB B W = 1296638073·B + 87092352·W + 827630481`.
* **`history_finv`**: the invariant along any cyclic history of admissible actions.
* **`fixed_regs_at`**: for every valid word, `reference H x = some o`, every cell list `cs` of the fixed
  history of `o`, every `u` with `Height W u`: every subexpression `e'` of every circuit of
  `facetExprs g` (twelve coordinates and `physicalArea`) of every reference-order fixed facet `g` has
  `annotate e' = some a` with `UB a UfinC` (input-independent; written unfolded) and
  `HP u (45·Bseq (B0of x H W) W 887 + 53) e'` (value at `u`, jet value and jet slope of bounded height).
  `Bseq`, `UfinC` are closed recursions, never evaluated.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.AnalyticCircuit ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionC.LiteralBodyCertificate
open ConvexUnfolding.SectionC.StellarOrientation ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData ConvexUnfolding.SectionC.FixedGuardConstruction
open ConvexUnfolding.SectionC.ReferenceEmission
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength reliefExponent compressionBits)
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionC.PointwiseEvaluation (value)
open ConvexUnfolding.SectionC.SourceCoefficientHeights (height_natCast height_power_two)
open ConvexUnfolding.SectionI.ReliefSelection (upperRelief lowerRelief reliefEpsilon baselineRelief
  baselinePrecision)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-! ## Heights of the fixed reliefs -/

def reliefH (N T m : Nat) : Nat := 105511+16*bitLength T+4*bitLength (N+1)+136*m

theorem pow_height (q : Rat) (m : Nat) (h : Height m q) : ∀ j, Height (j*m) (q^j)
  | 0 => by rw [Rat.pow_zero,Nat.zero_mul]; exact height_one
  | j+1 => by
    rw [Rat.pow_succ,Nat.succ_mul]
    exact height_mul (pow_height q m h j) h

theorem power_height (m : Nat) : Height m (power m) := height_power_two m

theorem relief_height (N T m k : Nat) (hT : 1≤T) :
    Height (reliefH N T m) (relief N T (1/power m) k) := by
  have hxi : Height m (1/power m) := by
    have := height_div height_one (power_height m); simpa using this
  delta relief literalReliefs
  by_cases hk : k<884
  · simp only [hk,↓reduceIte]
    have hrho : Height (800+bitLength T) (if k/68<4 then upperRelief T else -lowerRelief T) := by
      split
      · exact height_mono (Ext.upperRelief_height T) (by omega)
      · apply height_neg
        show Height _ (upperRelief T/power 32)
        exact height_mono (height_div (Ext.upperRelief_height T) (power_height 32)) (by omega)
    have htm : Height 614 (templateReliefs[k%68]?.getD 0) := by
      cases hq : templateReliefs[k%68]? with
      | none => exact height_mono height_zero (Nat.zero_le _)
      | some q => exact Ext.templateReliefs_height q (List.mem_of_getElem? hq)
    have hco : Height (100000+4*bitLength (N+1)+4*bitLength T+136*m)
        (if k/68<2 then reliefEpsilon N T*(1/power m)^(k+1) else 0) := by
      split
      · have hkm : (k+1)*m≤136*m := Nat.mul_le_mul_right m (by omega)
        exact height_mono (height_mul (Ext.reliefEpsilon_height N T) (pow_height _ m hxi (k+1))) (by omega)
      · exact height_mono height_zero (Nat.zero_le _)
    exact height_mono (height_mul hrho (height_add htm hco)) (by unfold reliefH; omega)
  · simp only [hk,↓reduceIte]
    have hb : ∀ i, Height (4096+16*bitLength T) (baselineRelief i T) := by
      intro i
      obtain ⟨s,hs,hlt⟩ := ReliefSelection.baselineRelief_dyadic i T hT
      rw [hs]
      have := height_div (height_natCast s _ (Nat.le_of_lt hlt)) (power_height (baselinePrecision T))
      exact height_mono this (by unfold baselinePrecision; omega)
    have hmono : 4096+16*bitLength T≤reliefH N T m := by unfold reliefH; omega
    split
    · exact height_mono (hb 0) hmono
    · split
      · exact height_mono (hb 1) hmono
      · exact height_mono (hb 2) hmono

/-! ## Heights of the coefficients -/

set_option exponentiation.threshold 1000 in
theorem coef_height_checked :
    (coefficients.all fun c => decide (c.b0.num.natAbs≤2^383) && decide (c.b0.den≤2^383) &&
      decide (c.b1.num.natAbs≤2^383) && decide (c.b1.den≤2^383) &&
      decide (c.b2.num.natAbs≤2^383) && decide (c.b2.den≤2^383))=true := by decide +kernel

set_option exponentiation.threshold 1000 in
theorem thirds_height : Height 383 thirds.b0 ∧ Height 383 thirds.b1 ∧ Height 383 thirds.b2 := by
  unfold Height thirds; decide +kernel

theorem coef_height (i : Nat) (sw : Bool) :
    Height 383 (coefficientAt coefficients i sw).b0 ∧ Height 383 (coefficientAt coefficients i sw).b1 ∧
      Height 383 (coefficientAt coefficients i sw).b2 := by
  have hc := List.all_eq_true.mp coef_height_checked
  have h : Height 383 (coefficients[i]?.getD thirds).b0 ∧ Height 383 (coefficients[i]?.getD thirds).b1 ∧
      Height 383 (coefficients[i]?.getD thirds).b2 := by
    cases he : coefficients[i]? with
    | none => exact thirds_height
    | some c =>
      have h' := hc c (List.mem_of_getElem? he)
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h'
      obtain ⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩ := h'
      exact ⟨⟨a1,a2⟩,⟨a3,a4⟩,⟨a5,a6⟩⟩
  unfold coefficientAt
  cases sw with
  | false => exact h
  | true => exact ⟨h.1,h.2.2,h.2.1⟩

/-! ## The full invariant and one birth -/

def hstepB (B W : Nat) : Nat := 1296638073*B+87092352*W+827630481
def ustep (U R : Nat) : Nat := stepU U R+U

def FInv (U Xd B : Nat) (u : Rat) (f : EFacet) : Prop :=
  BInv U Xd f ∧ (∀ e, e∈coordExprs f → Expr.AllSub (UBP U) e) ∧ (∀ e, e∈coordExprs f → Expr.AllSub (HP u B) e)

theorem finv_mono {U U' Xd Xd' B B' : Nat} {u : Rat} {f : EFacet} (h : FInv U Xd B u f) (hU : U≤U')
    (hX : Xd≤Xd') (hB : B≤B') : FInv U' Xd' B' u f :=
  ⟨binv_mono h.1 hU hX,fun e he => allSub_mono (ubp_mono hU) _ (h.2.1 e he),
    fun e he => allSub_mono (hp_mono hB) _ (h.2.2 e he)⟩

theorem finv_rotate {U Xd B : Nat} {u : Rat} (t : Turn) {f : EFacet} (h : FInv U Xd B u f) :
    FInv U Xd B u (rotate t f) :=
  ⟨binv_rotate t h.1,fun e he => h.2.1 e (coordExprs_rotate t f e he),
    fun e he => h.2.2 e (coordExprs_rotate t f e he)⟩

theorem holes_all (P : Expr → Prop) (f : EFacet) (b : Birth) (hU : ∀ e, e∈coordExprs f → Expr.AllSub P e)
    (hc : P (.const b.relief) ∧ P (.const b.b0) ∧ P (.const b.b1) ∧ P (.const b.b2) ∧ P (.const 0)) :
    ∀ i, Expr.AllSub P (facetHoles f b i) := by
  intro i
  match i with
  | 0 => exact hU _ (by simp [coordExprs,facetHoles])
  | 1 => exact hU _ (by simp [coordExprs,facetHoles])
  | 2 => exact hU _ (by simp [coordExprs,facetHoles])
  | 3 => exact hU _ (by simp [coordExprs,facetHoles])
  | 4 => exact hU _ (by simp [coordExprs,facetHoles])
  | 5 => exact hU _ (by simp [coordExprs,facetHoles])
  | 6 => exact hU _ (by simp [coordExprs,facetHoles])
  | 7 => exact hU _ (by simp [coordExprs,facetHoles])
  | 8 => exact hU _ (by simp [coordExprs,facetHoles])
  | 9 => exact hU _ (by simp [coordExprs,facetHoles])
  | 10 => exact hU _ (by simp [coordExprs,facetHoles])
  | 11 => exact hU _ (by simp [coordExprs,facetHoles])
  | 12 => exact hc.1
  | 13 => exact hc.2.1
  | 14 => exact hc.2.2.1
  | 15 => exact hc.2.2.2.1
  | _+16 => exact hc.2.2.2.2

theorem jlin_le_step (t : Tmpl) (B W : Nat)
    (ht : t.jlin.1≤1296638072 ∧ t.jlin.2.1≤87092352 ∧ t.jlin.2.2≤827630481) :
    linVal t.jlin B W+B≤hstepB B W := by
  unfold linVal hstepB
  have h1 := Nat.mul_le_mul_right B ht.1
  have h2 := Nat.mul_le_mul_right W ht.2.1
  omega

theorem jlin_apex : tApex.x.jlin=(1127511366,75732480,719678679) ∧ tApex.y.jlin=(1127511366,75732480,719678679) ∧
    tApex.z.jlin=(1296638072,87092352,827630481) := by decide

theorem jlin_normals :
    (tSide 0).normal.x.jlin=(1025748,69072,654845) ∧ (tSide 0).normal.y.jlin=(1025748,69072,654845) ∧
    (tSide 0).normal.z.jlin=(1025732,69088,654877) ∧ (tSide 1).normal.x.jlin=(1025748,69072,654845) ∧
    (tSide 1).normal.y.jlin=(1025748,69072,654845) ∧ (tSide 1).normal.z.jlin=(1025732,69088,654877) ∧
    (tSide 2).normal.x.jlin=(1025748,69072,654845) ∧ (tSide 2).normal.y.jlin=(1025748,69072,654845) ∧
    (tSide 2).normal.z.jlin=(1025732,69088,654877) := by decide

theorem ratBits_zero : ratBits (0:Rat)=1 := by decide

/-- **One birth, full invariant.** -/
theorem birth_step_full (f : EFacet) (b : Birth) (U Xd Xb R B W : Nat) (u : Rat) (hu : Height W u)
    (hf : FInv U Xd B u f) (hb : PositiveBirth b)
    (hXb : 1≤(Xb:Rat)*b.b0 ∧ 1≤(Xb:Rat)*b.b1 ∧ 1≤(Xb:Rat)*b.b2)
    (hc : (magnitudeExponent b.relief).getD 0≤U ∧ (magnitudeExponent b.b0).getD 0≤U ∧
      (magnitudeExponent b.b1).getD 0≤U ∧ (magnitudeExponent b.b2).getD 0≤U)
    (hbits : ratBits b.relief≤B ∧ ratBits b.b0≤B ∧ ratBits b.b1≤B ∧ ratBits b.b2≤B ∧ 1≤B)
    (hR : bitLength (Xb*Xd)≤R) :
    ∀ g, g∈split f b → FInv (ustep U R) (Xd*Xb) (hstepB B W) u g := by
  obtain ⟨hB,hA,hH⟩ := hf
  have hbinv := birth_step f b U Xd Xb R hB hb hXb hc hR
  have hdet : 1≤(Xd:Rat)*rabs f.jet.det := by rw [rabs_det f hB.1]; exact hB.2.1
  obtain ⟨_,iax,iay,iaz,i0x,i0y,i0z,i1x,i1y,i1z,i2x,i2y,i2z⟩ := birth_invok f b Xb Xd hB.1.1 hb hXb hdet
  have ubc : ∀ q : Rat, (magnitudeExponent q).getD 0≤U → UBP U (.const q) :=
    fun q hq => ⟨_,rfl,ub_mono (ub_const q) hq⟩
  have hpc : ∀ q : Rat, ratBits q≤B → HP u B (.const q) := fun q hq => hp_mono hq _ (hp_const u q)
  have hhA := holes_all (UBP U) f b hA ⟨ubc _ hc.1,ubc _ hc.2.1,ubc _ hc.2.2.1,ubc _ hc.2.2.2,
    ubc 0 (by simp [magnitudeExponent])⟩
  have hhH := holes_all (HP u B) f b hH ⟨hpc _ hbits.1,hpc _ hbits.2.1,hpc _ hbits.2.2.1,hpc _ hbits.2.2.2.1,
    hpc 0 (by rw [ratBits_zero]; exact hbits.2.2.2.2)⟩
  have LA := lin_sound_all (facetHoles f b) U (bitLength (Xb*Xd)) hhA
  have LH := jlin_sound (facetHoles f b) u B W hu hhH
  have T : ∀ t : Tmpl, InvOK (facetHoles f b) (bitLength (Xb*Xd)) t →
      (t.lin.1≤50170 ∧ t.lin.2.1≤3402 ∧ t.lin.2.2≤157407) →
      (t.jlin.1≤1296638072 ∧ t.jlin.2.1≤87092352 ∧ t.jlin.2.2≤827630481) →
      Expr.AllSub (UBP (ustep U R)) (t.fill (facetHoles f b)) ∧
        Expr.AllSub (HP u (hstepB B W)) (t.fill (facetHoles f b)) := by
    intro t hi hl hj
    refine ⟨allSub_mono (ubp_mono ?_) _ (LA t hi),allSub_mono (hp_mono (jlin_le_step t B W hj)) _ (LH t).2⟩
    have := lin_le_step t U _ R hl hR
    unfold ustep; omega
  obtain ⟨lax,lay,laz⟩ := lin_apex
  obtain ⟨l0x,l0y,l0z,l1x,l1y,l1z,l2x,l2y,l2z⟩ := lin_normals
  obtain ⟨jax,jay,jaz⟩ := jlin_apex
  obtain ⟨j0x,j0y,j0z,j1x,j1y,j1z,j2x,j2y,j2z⟩ := jlin_normals
  have hnew : ∀ e, e∈newExprs (facetHoles f b) →
      Expr.AllSub (UBP (ustep U R)) e ∧ Expr.AllSub (HP u (hstepB B W)) e := by
    intro e he
    simp only [newExprs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact T _ iax (by rw [lax]; decide) (by rw [jax]; decide)
    · exact T _ iay (by rw [lay]; decide) (by rw [jay]; decide)
    · exact T _ iaz (by rw [laz]; decide) (by rw [jaz]; decide)
    · exact T _ i0x (by rw [l0x]; decide) (by rw [j0x]; decide)
    · exact T _ i0y (by rw [l0y]; decide) (by rw [j0y]; decide)
    · exact T _ i0z (by rw [l0z]; decide) (by rw [j0z]; decide)
    · exact T _ i1x (by rw [l1x]; decide) (by rw [j1x]; decide)
    · exact T _ i1y (by rw [l1y]; decide) (by rw [j1y]; decide)
    · exact T _ i1z (by rw [l1z]; decide) (by rw [j1z]; decide)
    · exact T _ i2x (by rw [l2x]; decide) (by rw [j2x]; decide)
    · exact T _ i2y (by rw [l2y]; decide) (by rw [j2y]; decide)
    · exact T _ i2z (by rw [l2z]; decide) (by rw [j2z]; decide)
  have hUle : U≤ustep U R := by unfold ustep; omega
  have hBle : B≤hstepB B W := by unfold hstepB; omega
  have hold : ∀ e, e∈coordExprs f →
      Expr.AllSub (UBP (ustep U R)) e ∧ Expr.AllSub (HP u (hstepB B W)) e := fun e he =>
    ⟨allSub_mono (ubp_mono hUle) _ (hA e he),allSub_mono (hp_mono hBle) _ (hH e he)⟩
  intro g hg
  have hboth : ∀ e, e∈coordExprs g →
      Expr.AllSub (UBP (ustep U R)) e ∧ Expr.AllSub (HP u (hstepB B W)) e := by
    have hg' := hg
    rw [split_fill] at hg'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg'
    rcases hg' with rfl|rfl|rfl <;> intro e he <;>
      simp only [coordExprs,T3.fill,List.mem_cons,List.not_mem_nil,or_false] at he <;>
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first
      | (apply hold; simp [coordExprs]; done)
      | (apply hnew; simp [newExprs]; done)
  exact ⟨binv_mono (hbinv g hg) (by unfold ustep; omega) (Nat.le_refl _),fun e he => (hboth e he).1,
    fun e he => (hboth e he).2⟩

/-! ## Along the history -/

def ActOK2 (U0 Xb B0 : Nat) (a : Action) : Prop :=
  ActOK U0 Xb a ∧ ratBits a.birth.relief≤B0 ∧ ratBits a.birth.b0≤B0 ∧ ratBits a.birth.b1≤B0 ∧
    ratBits a.birth.b2≤B0

def Useq2 (U0 R : Nat) : Nat → Nat
  | 0 => U0
  | k+1 => ustep (Useq2 U0 R k) R

def Bseq (B0 W : Nat) : Nat → Nat
  | 0 => B0
  | k+1 => hstepB (Bseq B0 W k) W

theorem useq2_ge (U0 R : Nat) : ∀ k, U0≤Useq2 U0 R k
  | 0 => Nat.le_refl _
  | k+1 => by have := useq2_ge U0 R k; show U0≤ustep (Useq2 U0 R k) R; unfold ustep; omega

theorem bseq_ge (B0 W : Nat) : ∀ k, B0≤Bseq B0 W k
  | 0 => Nat.le_refl _
  | k+1 => by have := bseq_ge B0 W k; show B0≤hstepB (Bseq B0 W k) W; unfold hstepB; omega

theorem step_finv (fs : List EFacet) (s : Action) (out : List EFacet) (U U0 Xd Xb R B B0 W : Nat) (u : Rat)
    (hu : Height W u) (hXb : 1≤Xb) (hU0 : U0≤U) (hB0 : B0≤B) (hB1 : 1≤B0)
    (hf : ∀ f, f∈fs → FInv U Xd B u f) (ha : ActOK2 U0 Xb B0 s) (hR : bitLength (Xb*Xd)≤R)
    (ho : CyclicHistory.step fs s=some out) : ∀ f, f∈out → FInv (ustep U R) (Xd*Xb) (hstepB B W) u f := by
  unfold CyclicHistory.step at ho
  obtain ⟨f,hget,he⟩ := Option.bind_eq_some_iff.mp ho
  cases Option.some.inj he
  have hUle : U≤ustep U R := by unfold ustep; omega
  have hXle : Xd≤Xd*Xb := Nat.le_mul_of_pos_right Xd hXb
  have hBle : B≤hstepB B W := by unfold hstepB; omega
  obtain ⟨⟨hb,hX,hc⟩,r0,r1,r2,r3⟩ := ha
  have hc' : (magnitudeExponent s.birth.relief).getD 0≤U ∧ (magnitudeExponent s.birth.b0).getD 0≤U ∧
      (magnitudeExponent s.birth.b1).getD 0≤U ∧ (magnitudeExponent s.birth.b2).getD 0≤U :=
    ⟨by omega,by omega,by omega,by omega⟩
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with (hleft|hmid)|hright
  · exact finv_mono (hf g (List.mem_of_mem_take hleft)) hUle hXle hBle
  · exact birth_step_full _ s.birth U Xd Xb R B W u hu (finv_rotate s.turn (hf f (List.mem_of_getElem? hget)))
      hb hX hc' ⟨by omega,by omega,by omega,by omega,by omega⟩ hR g hmid
  · exact finv_mono (hf g (List.mem_of_mem_drop hright)) hUle hXle hBle

/-- **The full invariant along a cyclic history.** -/
theorem history_finv (U0 Xd0 Xb R B0 W : Nat) (u : Rat) (hu : Height W u) (hXb : 1≤Xb) (hB1 : 1≤B0) :
    ∀ (ss : List Action) (fs out : List EFacet) (k : Nat), CyclicHistory.history fs ss=some out →
      (∀ a, a∈ss → ActOK2 U0 Xb B0 a) → (∀ j, j<k+ss.length → bitLength (Xb*(Xd0*Xb^j))≤R) →
      (∀ f, f∈fs → FInv (Useq2 U0 R k) (Xd0*Xb^k) (Bseq B0 W k) u f) →
      ∀ f, f∈out → FInv (Useq2 U0 R (k+ss.length)) (Xd0*Xb^(k+ss.length)) (Bseq B0 W (k+ss.length)) u f
  | [], fs, out, k, ho, _, _, hf => by
    cases Option.some.inj ho; simpa using hf
  | s::ss, fs, out, k, ho, ha, hR, hf => by
    unfold CyclicHistory.history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    have hmid := step_finv fs s mid (Useq2 U0 R k) U0 (Xd0*Xb^k) Xb R (Bseq B0 W k) B0 W u hu hXb
      (useq2_ge U0 R k) (bseq_ge B0 W k) hB1 hf (ha s (by simp)) (hR k (by simp)) hm
    have e : Xd0*Xb^k*Xb=Xd0*Xb^(k+1) := by rw [Nat.pow_succ,Nat.mul_assoc]
    rw [e] at hmid
    have h := history_finv U0 Xd0 Xb R B0 W u hu hXb hB1 ss mid out (k+1) ho (fun a h => ha a (by simp [h]))
      (fun j hj => hR j (by simp only [List.length_cons]; omega)) hmid
    have e2 : k+1+ss.length=k+(s::ss).length := by simp only [List.length_cons]; omega
    rw [e2] at h
    exact h

/-! ## The actual fixed facets -/

theorem allSub_and {P Q : Expr → Prop} : ∀ e, Expr.AllSub P e → Expr.AllSub Q e → Expr.AllSub (fun e' => P e' ∧ Q e') e
  | .const _, h1, h2 => ⟨h1,h2⟩
  | .param, h1, h2 => ⟨h1,h2⟩
  | .neg a, h1, h2 => ⟨⟨h1.1,h2.1⟩,allSub_and a h1.2 h2.2⟩
  | .add a b, h1, h2 => ⟨⟨h1.1,h2.1⟩,allSub_and a h1.2.1 h2.2.1,allSub_and b h1.2.2 h2.2.2⟩
  | .mul a b, h1, h2 => ⟨⟨h1.1,h2.1⟩,allSub_and a h1.2.1 h2.2.1,allSub_and b h1.2.2 h2.2.2⟩
  | .inv a, h1, h2 => ⟨⟨h1.1,h2.1⟩,allSub_and a h1.2 h2.2⟩

theorem invok_phys (g : EFacet) (ho : Oriented g) : InvOK (facetHoles g zeroBirth) 0 tPhys := by
  have hc : (totalJet g.normal.z).value*(totalJet g.normal.z).value=1 := ho.1.2.2.2.2.1.1
  refine ⟨invok_of_noInv _ _ _ (by decide),⟨trivial,trivial⟩,?_,?_⟩
  · show (Jet.mul (Jet.constant 2) (totalJet g.normal.z)).value≠0
    rcases unit_cases _ hc with h1|h1 <;> simp [Jet.mul,Jet.constant,h1] <;> decide +kernel
  · show reciprocalExponent (Jet.mul (Jet.constant 2) (totalJet g.normal.z)).value≤0*0+3
    apply recip_unit
    rcases unit_cases _ hc with h1|h1 <;> simp [Jet.mul,Jet.constant,h1] <;> unfold rabs <;> decide +kernel

theorem jlin_phys : tPhys.jlin=(44,0,53) := by decide

theorem facetExprs_cases (g : EFacet) (e : Expr) (he : e∈facetExprs g) :
    e∈coordExprs g ∨ e=physicalArea g := by
  simp only [facetExprs,coordExprs,List.mem_cons,List.not_mem_nil,or_false] at he ⊢
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h]

/-- Registers of a facet with the full invariant. -/
theorem regs_of_finv (U X B W : Nat) (u : Rat) (hu : Height W u) (hB1 : 1≤B) (g : EFacet)
    (h : FInv U X B u g) : ∀ e, e∈facetExprs g →
      Expr.AllSub (fun e' => UBP (linVal tPhys.lin U 0+U) e' ∧ HP u (45*B+53) e') e := by
  intro e he
  have hUle : U≤linVal tPhys.lin U 0+U := by omega
  rcases facetExprs_cases g e he with hc|rfl
  · exact allSub_and _ (allSub_mono (ubp_mono hUle) _ (h.2.1 e hc)) (allSub_mono (hp_mono (by omega)) _ (h.2.2 e hc))
  · have hhA := holes_all (UBP U) g zeroBirth h.2.1 ⟨⟨_,rfl,ub_mono (ub_const 0) (by simp [magnitudeExponent])⟩,
      ⟨_,rfl,ub_mono (ub_const 0) (by simp [magnitudeExponent])⟩,⟨_,rfl,ub_mono (ub_const 0) (by simp [magnitudeExponent])⟩,
      ⟨_,rfl,ub_mono (ub_const 0) (by simp [magnitudeExponent])⟩,⟨_,rfl,ub_mono (ub_const 0) (by simp [magnitudeExponent])⟩⟩
    have hz : HP u B (.const 0) := hp_mono (by rw [ratBits_zero]; exact hB1) _ (hp_const u 0)
    have hhH := holes_all (HP u B) g zeroBirth h.2.2 ⟨hz,hz,hz,hz,hz⟩
    have LA := lin_sound_all _ U 0 hhA tPhys (invok_phys g h.1.1)
    have LH := (jlin_sound _ u B W hu hhH tPhys).2
    rw [fill_phys] at LA LH
    rw [jlin_phys] at LH
    refine allSub_and _ LA (allSub_mono (hp_mono ?_) _ LH)
    simp [linVal]; omega

theorem fixedR_bound (Xd0 Xb : Nat) (hXb : 1≤Xb) (j : Nat) (hj : j<887) :
    bitLength (Xb*(Xd0*Xb^j))≤fixedR Xd0 Xb := by
  apply bitLength_mono
  have e : Xb*(Xd0*Xb^j)=Xd0*Xb^(j+1) := by rw [Nat.pow_succ]; grind
  rw [e]
  have key : ∀ n, j+1≤n → Xd0*Xb^(j+1)≤Xd0*Xb^n :=
    fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hXb hn)
  exact key 887 (by omega)

/-- The input-independent annotation bound (never evaluated; statements use the unfolded form so
that no elaboration step tries to compute it). -/
def UfinC : Nat := linVal tPhys.lin (Useq2 U0C (fixedR Xd0C XbC) 887) 0+Useq2 U0C (fixedR Xd0C XbC) 887
def B0of (N T m W : Nat) : Nat := macroB W+reliefH N T m+384

/-- **Every register of every reference-order fixed facet**, at every `u` with `Height W u`. -/
theorem fixed_regs_at (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) (H : W → Nat)
    (o : SectionD.BinarySourceAssembly.Output) (hr : reference H x=some o) (cs : List Cell)
    (hlen : cs.length=1798)
    (hcyc : CyclicHistory.history (MacroCircuitLift.facets o.environment)
      (fixedActions (relief (srcN x) (srcT x) (1/power (reliefExponent (H x)))))=some (cs.map Cell.facet))
    (u : Rat) (Wd : Nat) (hu : Height Wd u) :
    ∀ g, g∈(referenceCells cs hlen).map Cell.facet → ∀ e, e∈facetExprs g →
      Expr.AllSub (fun e' => UBP (linVal tPhys.lin (Useq2 U0C (fixedR Xd0C XbC) 887) 0+
          Useq2 U0C (fixedR Xd0C XbC) 887) e' ∧
        HP u (45*Bseq (B0of (srcN x) (srcT x) (reliefExponent (H x)) Wd) Wd 887+53) e') e := by
  have hr' : Interface.referenceOf relief x (compressionBits (H x))
      (1/power (reliefExponent (H x)))=some o := hr
  obtain ⟨_,hTx,_,_,_,_,_,hT,_⟩ := source_link x src hx _ _ o hr'
  have hT1 : 1≤srcT x := by rw [←hTx]; exact hT
  obtain ⟨_,_,hrun,_⟩ := reference_decomposition x src hx _ _ o hr'
  have hxi := ReliefSelection.reliefParameter_bounds (H x)
  -- the constants
  generalize hB0 : B0of (srcN x) (srcT x) (reliefExponent (H x)) Wd=B0
  have hB1 : 1≤B0 := by rw [←hB0]; unfold B0of; omega
  have hmacro : macroB Wd≤B0 := by rw [←hB0]; unfold B0of; omega
  have hrel : ∀ j, ratBits (relief (srcN x) (srcT x) (1/power (reliefExponent (H x))) j)≤B0 := by
    intro j
    have := ratBits_of_height _ _ (relief_height (srcN x) (srcT x) (reliefExponent (H x)) j hT1)
    rw [←hB0]; unfold B0of; omega
  have hact : ∀ a, a∈fixedActions (relief (srcN x) (srcT x) (1/power (reliefExponent (H x)))) →
      ActOK2 U0C XbC B0 a := by
    intro a ha
    refine ⟨fixed_actions_ok x src hx _ hxi.1 hxi.2 a ha,?_⟩
    obtain ⟨i,sw,j,hb⟩ := actions_birth _ _ 0 _ a ha
    obtain ⟨c0,c1,c2⟩ := coef_height i sw
    have b384 : 384≤B0 := by rw [←hB0]; unfold B0of; omega
    rw [hb]
    exact ⟨hrel j,Nat.le_trans (ratBits_of_height _ _ c0) b384,Nat.le_trans (ratBits_of_height _ _ c1) b384,
      Nat.le_trans (ratBits_of_height _ _ c2) b384⟩
  have hR : ∀ j, j<0+(fixedActions (relief (srcN x) (srcT x) (1/power (reliefExponent (H x))))).length →
      bitLength (XbC*(Xd0C*XbC^j))≤fixedR Xd0C XbC := by
    intro j hj
    rw [fixed_actions_count] at hj
    exact fixedR_bound Xd0C XbC one_le_XbC j (by omega)
  have hinit : ∀ f, f∈MacroCircuitLift.facets o.environment →
      FInv (Useq2 U0C (fixedR Xd0C XbC) 0) (Xd0C*XbC^0) (Bseq B0 Wd 0) u f := by
    intro f hf
    have hb := macro_initial o.environment hrun f hf
    refine ⟨by rw [Nat.pow_zero,Nat.mul_one]; exact hb,fun e he => ?_,fun e he => ?_⟩ <;>
      rcases macro_coords o.environment f hf e he with h|⟨i,h⟩
    · rw [h]; exact ⟨_,rfl,ub_mono (ub_const 0) (by simp [magnitudeExponent])⟩
    · rw [h]; exact (macro_regs_all o.environment hrun u Wd hu i).1
    · rw [h]; exact hp_mono (by rw [ratBits_zero]; exact hB1) _ (hp_const u 0)
    · rw [h]; exact allSub_mono (hp_mono hmacro) _ (macro_regs_all o.environment hrun u Wd hu i).2
  intro g hg
  obtain ⟨t,f,hf,rfl⟩ := mem_referenceCells_facet cs hlen g hg
  have hb := history_finv U0C Xd0C XbC (fixedR Xd0C XbC) B0 Wd u hu one_le_XbC hB1 _ _ _ 0 hcyc hact hR hinit f hf
  rw [fixed_actions_count,Nat.zero_add] at hb
  exact regs_of_finv _ _ _ Wd u hu (Nat.le_trans hB1 (bseq_ge B0 Wd 887)) _ (finv_rotate t hb)

end ConvexUnfolding.SectionI.Con
