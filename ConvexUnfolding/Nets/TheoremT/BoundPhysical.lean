module
public import ConvexUnfolding.Nets.TheoremT.S6

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Corner-preserving physical S6 witness

The signed body array retains the same permutation as the reference and
the first-order field. This permits matching individual hinge endpoints.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.FacePairs
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionB.FiniteSchedule
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.MaskAdapter

open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
noncomputable section

def BodyBound (x M : W) (X Lay : Fib.RLayout) (V : Fib.RField) (C Γ : Rat) : Prop :=
  let I := Labels.recordInput x M
  ∃ (o : SectionD.BinarySourceAssembly.Output) (Bod q : Fib.RLayout) (U : Fib.RField),
    Con.reference Ext.coeffHeight x=some o ∧ Unfolding I Bod ∧ Fib.RefTreeGeometry I (Labels.recordPoint x o M) q ∧
    FirstOrderField I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
      (DeterministicTreeChecker.right I) q (Labels.recordHeight x o M) U ∧
    CorTF I.length Bod q U (AdmW 4) C Γ ∧ X=SectionI.Fib.CP.pX (SectionI.Fib.FwdB2.sgnP q) Bod ∧
    Lay=SectionI.Fib.CP.pX (SectionI.Fib.FwdB2.sgnP q) q ∧ V=SectionI.Fib.CP.pV (SectionI.Fib.FwdB2.sgnP q) U

theorem physical_of_route (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference Ext.coeffHeight x=some o)
    (mask : W) (hroute : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask)) :
    ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (C Γ : Rat),
      Fib.TDataRef x mask X Lay V C Γ ∧ BodyBound x mask X Lay V C Γ ∧ C<sideGap x ∧ Γ<rowGap x := by
  let I := Labels.recordInput x mask
  let Rr := 16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N))
  let C := SectionI.Fib.CT.C5 Ext.coeffHeight x o 4 Rr (I.length-1)
  let Γ := SectionI.Fib.CT.G Ext.coeffHeight x o
  obtain ⟨Bod,Lay,U,hB,hRef,hU,hT,hsg⟩ := raw_reference_data x src hx o hr mask hroute
  have hd : SectionI.Fib.CT.DevData (Labels.mesh x) mask Bod Lay U 4 C Γ := ⟨hB,hT⟩
  have hD := SectionI.Fib.FwdB2.tData2_of_devData (Labels.mesh x) mask Bod Lay U 4 C Γ hd (by decide) hsg
  have hc : I.length≤1798+2*srcN x := Nat.le_of_eq (Labels.record_count x src hx mask hroute)
  have hDL := body7_depth_bound Ext.coeffHeight x o I.length hc
  have hR0 : 0≤Rr := Rat.mul_nonneg (by decide) (power_nonneg _)
  have hGaps := thresholds_con7 Ext.coeffHeight x src hx o hr 4 Rr (I.length-1)
    (by decide) (by decide) hR0 (Rat.le_refl) hDL
  refine ⟨SectionI.Fib.CP.pX (SectionI.Fib.FwdB2.sgnP Lay) Bod,
    SectionI.Fib.CP.pX (SectionI.Fib.FwdB2.sgnP Lay) Lay,
    SectionI.Fib.CP.pV (SectionI.Fib.FwdB2.sgnP Lay) U,C,Γ,?_,⟨o,Bod,Lay,U,hr,hB,hRef,hU,hT,rfl,rfl,rfl⟩,hGaps.1,hGaps.2⟩
  exact ⟨hD,⟨o,Lay,U,hr,hRef,hU,rfl,rfl⟩⟩

theorem forward_physical (x : W) (src : BinarySource.Source) (e σ β : W) (hf : Fib.DecodedForward x src e σ β) :
    let M := SectionI.Fib.FwdC.fwd (Labels.mesh x) x e σ β
    ∃ (X Lay : Fib.RLayout) (V : Fib.RField) (C Γ : Rat),
      Fib.TDataRef x M X Lay V C Γ ∧ BodyBound x M X Lay V C Γ ∧ C<sideGap x ∧ Γ<rowGap x := by
  intro M
  obtain ⟨hx,hd,hσ,hT,hβ⟩ := hf
  obtain ⟨o,hr,_⟩ := Con.construct_spec x src hx (compressionBits (Ext.coeffHeight x))
    (1/power (reliefExponent (Ext.coeffHeight x)))
  exact physical_of_route x src hx o hr M (Labels.forward_route x src hx e σ β hd hσ hT hβ)

#print axioms forward_physical
end
end ConvexUnfolding.SectionK.FacePairs
