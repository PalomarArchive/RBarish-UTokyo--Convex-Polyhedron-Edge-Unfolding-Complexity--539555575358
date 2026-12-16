module
public import ConvexUnfolding.Nets.TheoremT.MixedInteriorRootLabels
public import ConvexUnfolding.Nets.Obstruction.MixedBoundaryPaid
public import ConvexUnfolding.Nets.Obstruction.MixedRootPayments
public import ConvexUnfolding.Nets.Obstruction.MixedExceptionalPayment
public import ConvexUnfolding.Nets.Obstruction.PhysicalRowSpecs

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Every shared-root source/exterior pair is paid on the original checker
records. The two end caps and the bottom use their fixed crossing census.
Each interior source face has exactly one root and twelve candidate rows.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskPermutation ConvexUnfolding.MaskAdapter ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionK.SourceSpokes ConvexUnfolding.SectionK.FacePairs
noncomputable section

theorem shared_root_payment : SharedRootRows := by
  intro x src e σ β X Lay V C Γ hf he hD bound hC hΓ m M f g fs ge shared i j sep un
  let N := srcN x
  let fi := Labels.faceInTree x M
  let fe := exteriorTreeFace x M
  have hn : 0<N := Val.srcN_pos x src hf.1
  obtain ⟨v⟩ := actual_root_view x src e σ β hf X Lay V C Γ bound
  have fixed (k : Nat) (hk : k=0 ∨ k=1 ∨ k=4) (fk : f=boundaryFace N k) :
      PaidPair x e m M X Lay V (fi f) (fe g) := by
    subst f
    rcases fixed_boundary_payment x src e σ β hf he X Lay V C Γ hD bound hC hΓ k g hk ge shared sep with done|active
    · exact done
    · rcases active with ⟨rfl,hg⟩|⟨rfl,hg⟩|⟨rfl,hg⟩
      · have ok : g∈bottomFaces 0 := by simp [bottomFaces]; omega
        have eq : sideFace N 0 0=boundaryFace N 0 := by simp [boundaryFace,sideFace,hn]
        have paid := bottom_root_payment src hf he v hD bound hC hΓ 0 g 0 (by decide) ok hn
        rw [show srcN x=N from rfl,eq] at paid
        exact paid un
      · have ok : g∈bottomFaces 1 := by simp [bottomFaces]; omega
        have eq : sideFace N 1 0=boundaryFace N 1 := by simp [boundaryFace,sideFace,hn]
        have paid := bottom_root_payment src hf he v hD bound hC hΓ 1 g 0 (by decide) ok hn
        rw [show srcN x=N from rfl,eq] at paid
        exact paid un
      · have side (r : Nat) (hr : r<2) (h : UpperFaces r g) : PaidPair x e m M X Lay V (fi (boundaryFace N 4)) (fe g) := by
          have paid := upper_root_payment (Lay:=Lay) (V:=V) src hf v hC hΓ r g N hr h hn (Nat.le_refl N)
          have bf : boundaryFace N 4=2*N := by simp [boundaryFace]
          rw [bf]
          simpa only [show srcN x=N from rfl,sideFace,Nat.lt_irrefl,ite_false] using paid
        rcases hg with h|h|h|h
        · exact side 0 (by decide) (Or.inl ⟨rfl,Or.inl h⟩)
        · exact side 1 (by decide) (Or.inr ⟨rfl,Or.inl h⟩)
        · exact side 1 (by decide) (Or.inr ⟨rfl,Or.inr h⟩)
        · exact side 0 (by decide) (Or.inl ⟨rfl,Or.inr h⟩)
  by_cases h0 : f=0
  · exact fixed 0 (by decide) h0
  by_cases h1 : f=1
  · exact fixed 1 (by decide) h1
  by_cases hN : f=2*N
  · exact fixed 4 (by decide) hN
  let r := f%2
  let a := f/2
  have hr : r<2 := Nat.mod_lt _ (by decide)
  have ha : 0<a := by dsimp [a]; omega
  have fsN : f≤2*N := fs
  have han : a<N := by dsimp only [a]; omega
  have eq : sideFace N r a=f := by simp only [sideFace,if_pos han,r,a]; omega
  have shares : ¬NoCommonRoot N (sideFace N r a) g := by rw [eq]; exact shared
  have candidates := source_interior_faces N r a g hr ha han ge shares
  have cover : g∈bottomFaces r ∨ UpperFaces r g ∨ (r=0 ∧ g=139) ∨ (r=1 ∧ g=141) := by
    rcases (show r=0 ∨ r=1 by omega) with h|h <;>
      simp [h,interiorRootFaces,bottomFaces,UpperFaces] at candidates ⊢ <;> omega
  change Strong.PairClasses.Unglued m M (FwdB2.mfOf m M (fi f)) (FwdB2.mfOf m M (fe g)) at un
  change PaidPair x e m M X Lay V (fi f) (fe g)
  rw [←eq] at un ⊢
  rcases cover with h|h|h
  · exact bottom_root_payment src hf he v hD bound hC hΓ r g a hr h han un
  · exact upper_root_payment src hf v hC hΓ r g a hr h ha (Nat.le_of_lt han)
  · exact exceptional_root_payment src hf v hC hΓ r g a hr h ha han

#print axioms shared_root_payment
end
end ConvexUnfolding.SectionK.MixedFaces
