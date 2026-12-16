module

public import ConvexUnfolding.Nets.Body.RegInduction

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Register-level bounds of the fixed part: `RegBitsFixed`, and the facts behind `NodesFit0`/`AnnFit`

Module `ConvexUnfolding.Nets.Body.RegFinal`, namespace
`ConvexUnfolding.SectionI.Con`. Here `n = |x| + H x` and "register" means every subexpression of every
circuit of `facetExprs g` (12 coordinates and `physicalArea g`) of every reference-order fixed facet `g`
of `reference H x` (the cells `cs` of its fixed cyclic history).

**Proved (no hypotheses):**
* `regBits_fixed : ∃ c d, RegBitsFixed c d` — every register has `ratBits (value (4^-k) e') ≤ c·(k+n²)+d`,
with the explicit
  `c = 45·pB 887·(2·(PM+1)+432)`, `d = 45·(pB 887·C0 + qB 887)+54`, `C0 = QM + 109706` (`regBits_fixed_explicit`).
* `fixed_reg_facts : FixedRegFacts UfinC (45·pB 887·432) (45·(pB 887·C0 + qB 887)+54)` — every register `e'` has
  `annotate e' = some a` with all majorant exponents and the domain `≤ UfinC` (input-independent), and
  `ratBits a.jet.value`, `ratBits a.jet.slope`, `ratBits (value 0 e') ≤ cJ·n² + dJ`. These are the
  fixed-part ingredients of REG2's `AnnFit` and `NodesFit0` (`annSize` = sizes of jet value, slope, three
  majorant exponents and domain; `ratSize` is REG's encoding size, linear in `ratBits`).
`pB`, `qB`, `UfinC` are closed recursions; nothing astronomically large is evaluated.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.FixedGuardData ConvexUnfolding.SectionC.ReferenceEmission
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength reliefExponent compressionBits)
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionC.PointwiseEvaluation (value)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-! ## The affine envelope of `Bseq` -/

def pB : Nat → Nat
  | 0 => 1
  | j+1 => 1296638073*pB j+87092352

def qB : Nat → Nat
  | 0 => 0
  | j+1 => 1296638073*qB j+827630481

theorem bseq_le (B0 W : Nat) : ∀ j, Bseq B0 W j≤pB j*(B0+W)+qB j
  | 0 => by simp [Bseq,pB,qB]
  | j+1 => by
    have ih := bseq_le B0 W j
    show hstepB (Bseq B0 W j) W≤(1296638073*pB j+87092352)*(B0+W)+(1296638073*qB j+827630481)
    unfold hstepB
    have h1 := Nat.mul_le_mul_left 1296638073 ih
    have e : (1296638073*pB j+87092352)*(B0+W)=1296638073*(pB j*(B0+W))+87092352*(B0+W) := by grind
    rw [e]; rw [Nat.mul_add] at h1
    omega

theorem arithA (P Q X k n2 A C0 : Nat) (hX : X≤A*k+432*n2+C0) :
    45*(P*X+Q)+54≤45*P*(A+432)*(k+n2)+(45*(P*C0+Q)+54) := by
  have h1 : P*X≤P*(A*k+432*n2+C0) := Nat.mul_le_mul_left P hX
  have e1 : P*(A*k+432*n2+C0)=P*A*k+432*(P*n2)+P*C0 := by grind
  have e2 : 45*P*(A+432)*(k+n2)=45*(P*A*k)+45*(P*A*n2)+19440*(P*k)+19440*(P*n2) := by grind
  omega

/-- The initial height bound, in terms of the input size. -/
theorem b0_le (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) (H : W → Nat) (Wd : Nat) :
    B0of (srcN x) (srcT x) (reliefExponent (H x)) Wd+Wd≤
      (7541324813229314871+1)*Wd+432*((x.length+H x)^2)+(3251660959858021359002+109706) := by
  have hsz := Ext.source_sizes hx
  have hl := ReliefSelection.bitLength_le_self (srcN x+1)
  have hm : reliefExponent (H x)=2*H x+12 := rfl
  have hn : x.length+H x≤(x.length+H x)^2 := by rw [Nat.pow_two]; exact Nat.le_mul_self _
  unfold B0of macroB reliefH PM QM
  rw [hm]
  omega

/-- **CON's register-level obligation (fixed part), explicit constants.** -/
theorem regBits_fixed_explicit :
    RegBitsFixed (45*pB 887*(2*(7541324813229314871+1)+432))
      (45*(pB 887*(3251660959858021359002+109706)+qB 887)+54) := by
  intro x src H hx o hr cs hlen hcyc k g hg e he
  have hs : Height k (squeezeOf k) := by
    have := height_div height_one (power_height k); simpa [squeezeOf] using this
  have hu : Height (2*k) (squeezeOf k*squeezeOf k) := by
    have := height_mul hs hs; rw [show 2*k=k+k by omega]; exact this
  have hA := fixed_regs_at x src hx H o hr cs hlen hcyc _ (2*k) hu g hg e he
  refine allSub_mono ?_ e hA
  intro e' ⟨_,hH,_,_⟩
  have h1 := ratBits_of_height _ _ hH
  have h2 := bseq_le (B0of (srcN x) (srcT x) (reliefExponent (H x)) (2*k)) (2*k) 887
  have h3 := b0_le x src hx H (2*k)
  generalize pB 887=P at h2 ⊢
  generalize qB 887=Q at h2 ⊢
  generalize Bseq (B0of (srcN x) (srcT x) (reliefExponent (H x)) (2*k)) (2*k) 887=Bv at h1 h2
  generalize B0of (srcN x) (srcT x) (reliefExponent (H x)) (2*k)+2*k=X at h2 h3
  generalize (x.length+H x)^2=n2 at h3 ⊢
  have h4 := arithA P Q X k n2 (2*(7541324813229314871+1)) (3251660959858021359002+109706) (by omega)
  have h5 := Nat.mul_le_mul_left 45 h2
  omega

theorem regBits_fixed : ∃ c d, RegBitsFixed c d := ⟨_,_,regBits_fixed_explicit⟩

/-! ## Jets and values at `0` (fixed-part ingredients of `NodesFit0` and `AnnFit`) -/

/-- Annotation, jet and `u = 0` value bounds for every register of every reference-order fixed facet. -/
def FixedRegFacts (U cJ dJ : Nat) : Prop :=
  ∀ x src (H : W → Nat), BinarySource.parse x=some src → ∀ o, reference H x=some o →
    ∀ (cs : List Cell) (hlen : cs.length=1798),
      CyclicHistory.history (MacroCircuitLift.facets o.environment)
        (fixedActions (relief (srcN x) (srcT x) (1/power (reliefExponent (H x)))))=some (cs.map Cell.facet) →
      ∀ g, g∈(referenceCells cs hlen).map Cell.facet → ∀ e, e∈facetExprs g →
        Expr.AllSub (fun e' => (∃ a, annotate e'=some a ∧ UB a U ∧
            ratBits a.jet.value≤cJ*(x.length+H x)^2+dJ ∧ ratBits a.jet.slope≤cJ*(x.length+H x)^2+dJ) ∧
          ratBits (value 0 e')≤cJ*(x.length+H x)^2+dJ) e

/-- **Fixed-part register facts** (explicit constants). -/
theorem fixed_reg_facts :
    FixedRegFacts (linVal tPhys.lin (Useq2 U0C (fixedR Xd0C XbC) 887) 0+Useq2 U0C (fixedR Xd0C XbC) 887)
      (45*pB 887*432) (45*(pB 887*(3251660959858021359002+109706)+qB 887)+54) := by
  intro x src H hx o hr cs hlen hcyc g hg e he
  have hA := fixed_regs_at x src hx H o hr cs hlen hcyc 0 0 height_zero g hg e he
  refine allSub_mono ?_ e hA
  intro e' ⟨⟨a,ha,hub⟩,hv,hjv,hjs⟩
  have hj := annotate_jet_eq _ _ ha
  have h2 := bseq_le (B0of (srcN x) (srcT x) (reliefExponent (H x)) 0) 0 887
  have h3 := b0_le x src hx H 0
  have key : ∀ q : Rat, Height (45*Bseq (B0of (srcN x) (srcT x) (reliefExponent (H x)) 0) 0 887+53) q →
      ratBits q≤45*pB 887*432*(x.length+H x)^2+(45*(pB 887*(3251660959858021359002+109706)+qB 887)+54) := by
    intro q hq
    have h1 := ratBits_of_height _ _ hq
    generalize pB 887=P at h2 ⊢
    generalize qB 887=Q at h2 ⊢
    generalize Bseq (B0of (srcN x) (srcT x) (reliefExponent (H x)) 0) 0 887=Bv at h1 h2
    generalize B0of (srcN x) (srcT x) (reliefExponent (H x)) 0+0=X at h2 h3
    generalize (x.length+H x)^2=n2 at h3 ⊢
    have h4 := arithA P Q X 0 n2 0 (3251660959858021359002+109706) (by omega)
    have h5 := Nat.mul_le_mul_left 45 h2
    rw [Nat.zero_add,Nat.zero_add] at h4
    omega
  refine ⟨⟨a,ha,hub,?_,?_⟩,key _ hv⟩
  · rw [hj]; exact key _ hjv
  · rw [hj]; exact key _ hjs

end ConvexUnfolding.SectionI.Con
