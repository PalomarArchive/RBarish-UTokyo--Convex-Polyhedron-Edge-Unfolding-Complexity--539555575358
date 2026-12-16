module
public import ConvexUnfolding.Nets.TheoremT.MixedRootLabels
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryFaces
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
public import ConvexUnfolding.Nets.Tables.RootMassFaces
public import ConvexUnfolding.Nets.Tables.ReliefPacketStrain

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Literal shared-root tests for the fixed source boundary
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development.SourceFlat

theorem shared_root_upper (N f g : Nat) (hg : g<1797) (shared : ¬NoCommonRoot N f g) : g<561 := by
  apply Classical.byContradiction
  intro hh
  have guard := RootMass.lower_face_labels g (by omega) hg
  simp only [RootMass.lowerFaceCheck,RootMass.lowerPoint,Bool.and_eq_true,decide_eq_true_eq] at guard
  apply shared
  intro a b ha eq
  rw [eq] at ha
  rcases fin3_cases b with rfl|rfl|rfl
  · change (F0 g).1<3 at ha; omega
  · change (F0 g).2.1<3 at ha; omega
  · change (F0 g).2.2<3 at ha; omega

private theorem has_common (a b : Nat × Nat × Nat) (i j : Fin 3) (lt : at3 a i.val<3)
    (eq : at3 a i.val=at3 b j.val) : commonRoot a b=true := by
  apply List.any_eq_true.mpr
  refine ⟨at3 a i.val,?_,Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt,?_⟩⟩
  · rcases fin3_cases i with rfl|rfl|rfl <;> simp [at3]
  · simp only [Bool.or_eq_true,beq_iff_eq]
    rcases fin3_cases j with rfl|rfl|rfl
    · exact Or.inl (Or.inl eq)
    · exact Or.inl (Or.inr eq)
    · exact Or.inr eq

theorem fixed_shared_root (N k g : Nat) (hn : 0<N) (hk : k=0 ∨ k=1 ∨ k=4)
    (shared : ¬NoCommonRoot N (boundaryFace N k) g) : commonRoot (shape k) (tabLabels g)=true := by
  have ids (i : Fin 3) (h : label N (boundaryFace N k) i<3) :
      label N (boundaryFace N k) i=at3 (shape k) i.val := by
    rcases hk with rfl|rfl|rfl
    · change Labels.labelAt (SectionG.SourcePatchLabels.gen 2 285 N 0) i=_
      rw [gen_left N 0 hn]
      change Labels.labelAt (SectionG.SourcePatchLabels.gen 2 285 N 0) i<3 at h
      rw [gen_left N 0 hn] at h
      rcases fin3_cases i with rfl|rfl|rfl <;> first | rfl | exact False.elim ((by decide : ¬285<3) h)
    · change Labels.labelAt (SectionG.SourcePatchLabels.gen 2 285 N 1) i=_
      rw [gen_right N 0 hn]
      change Labels.labelAt (SectionG.SourcePatchLabels.gen 2 285 N 1) i<3 at h
      rw [gen_right N 0 hn] at h
      rcases fin3_cases i with rfl|rfl|rfl <;> first | rfl | exact False.elim ((by decide : ¬285<3) h)
    · change Labels.labelAt (SectionG.SourcePatchLabels.gen 2 285 N (2*N)) i=_
      rw [gen_base N hn]
      change Labels.labelAt (SectionG.SourcePatchLabels.gen 2 285 N (2*N)) i<3 at h
      rw [gen_base N hn] at h
      rcases fin3_cases i with rfl|rfl|rfl <;> first | rfl | change 284+N<3 at h; omega
  apply Classical.byContradiction
  intro nope
  apply shared
  intro i j h eq
  have hi := ids i h
  have hj : Labels.labelAt (F0 g) j=at3 (tabLabels g) j.val := by rw [show tabLabels g=F0 g from lkF g]; rfl
  exact nope (has_common _ _ i j (hi ▸ h) (hi.symm.trans (eq.trans hj)))

#print axioms fixed_shared_root
#print axioms shared_root_upper
end ConvexUnfolding.SectionK.MixedFaces
