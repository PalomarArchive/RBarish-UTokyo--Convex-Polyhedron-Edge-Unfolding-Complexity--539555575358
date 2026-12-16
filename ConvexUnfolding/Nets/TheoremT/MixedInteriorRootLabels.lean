module
public import ConvexUnfolding.Nets.TheoremT.MixedSharedBoundaryLabels
public import ConvexUnfolding.Nets.TheoremT.MixedRootDirections

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The nonboundary source faces have exactly one original root. Its mesh
label limits every shared exterior face to twelve literal indices.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development.SourceFlat ConvexUnfolding.SectionK.SourceSpokes

private def rowRoots (g : Nat) : Bool := [0,1].all (fun r => [0,1,2].all (fun k =>
  (at3 (tabLabels g) k != r) || (interiorRootFaces r).contains g))

set_option maxRecDepth 8192 in
private theorem all_row_roots : (List.range 561).all rowRoots=true := by decide +kernel

private theorem exterior_root_faces (r g : Nat) (hr : r<2) (hg : g<561) (k : Fin 3)
    (h : Labels.labelAt (F0 g) k=r) : g∈interiorRootFaces r := by
  have er : r∈[0,1] := by simp; omega
  have ek : k.val∈[0,1,2] := by simp; omega
  have key := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all_row_roots g (List.mem_range.mpr hg)) r er) k.val ek
  have eq : at3 (tabLabels g) k.val=r := by rw [show tabLabels g=F0 g from lkF g]; exact h
  simpa [eq,List.contains_iff_mem] using key

theorem source_interior_faces (N r a g : Nat) (hr : r<2) (ha : 0<a) (han : a<N) (hg : g<1797)
    (shared : ¬NoCommonRoot N (sideFace N r a) g) : g∈interiorRootFaces r := by
  have gb := shared_root_upper N _ g hg shared
  have one (k : Fin 3) (h : label N (sideFace N r a) k<3) : label N (sideFace N r a) k=r := by
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · simp only [sideFace,han,ite_true,Nat.add_zero,label,gen_left N a han] at h ⊢
      rcases fin3_cases k with rfl|rfl|rfl
      · change prevLabel a<3 at h; simp only [prevLabel,if_neg (Nat.ne_of_gt ha)] at h; omega
      · rfl
      · change 285+a<3 at h; omega
    · simp only [sideFace,han,ite_true,label,gen_right N a han] at h ⊢
      rcases fin3_cases k with rfl|rfl|rfl
      · rfl
      · change prevLabel a<3 at h; simp only [prevLabel,if_neg (Nat.ne_of_gt ha)] at h; omega
      · change 285+a<3 at h; omega
  apply Classical.byContradiction
  intro h
  apply shared
  intro k j lt eq
  exact h (exterior_root_faces r g hr gb j (eq.symm.trans (one k lt)))

#print axioms source_interior_faces
end ConvexUnfolding.SectionK.MixedFaces
