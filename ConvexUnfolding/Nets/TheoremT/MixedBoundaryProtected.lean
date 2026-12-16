module
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryAssembly
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryPath

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The protected source-cap pairs are disjoint as closed developed faces
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
noncomputable section

theorem protected_boundary (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β) (X Lay : SectionJ.Fib.RLayout)
    (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hBody : FacePairs.BodyBound x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hC : C<sideGap x) (hΓ : Γ<rowGap x) (hx1 : Ext.x1 coeffHeight x e=true)
    (k g : Nat) (hk : k=0 ∨ k=1 ∨ k=4) (hg : g<561)
    (plans : hasBoundary k g 0=true ∨ (k<2 ∧ hasBoundary k g (2-k)=true ∧ hasBoundary (1-k) g 0=true)) :
    let N := srcN x
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let fi := Labels.faceInTree x M
    let j := exteriorTreeFace x M g
    ¬Strong.PairClasses.SameAsm N e (FwdB2.mfOf (Labels.mesh x) M (fi (boundaryFace N k)))
      (FwdB2.mfOf (Labels.mesh x) M j) → ClosedApart (X (fi (boundaryFace N k))) (X j) := by
  intro N M fi j separated
  apply protected_by_ports x src e σ β hfwd X Lay V C Γ hD hBody hC k g hk hg plans _ separated
  intro b hb flag
  exact port_closed_apart x src e σ β hfwd X Lay V C Γ hD hC hΓ hx1 b g hb (by omega) flag

#print axioms protected_boundary
end
end ConvexUnfolding.SectionK.MixedFaces
