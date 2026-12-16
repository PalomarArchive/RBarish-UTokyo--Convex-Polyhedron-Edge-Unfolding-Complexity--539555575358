module
public import ConvexUnfolding.Nets.Unfoldings.ExteriorAssemblyClass
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryFaces

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The protecting port and the tested exterior face lie in different assemblies
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.Strong
open ConvexUnfolding.SectionI.CanB ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.Development.AssemblyGraph ConvexUnfolding.SectionK.AssemblyFaces

def capPort (k : Nat) := if k=0 then 2 else if k=1 then 1 else 0

def capLocal (k : Nat) := if k=0 then 0 else if k=1 then 1 else 2

theorem cap_codes (N k : Nat) (hk : k=0 ∨ k=1 ∨ k=4) :
    capPort k<3 ∧ capLocal k<3 ∧ phiN N (capLocal k)=boundaryFace N k ∧
      portFace N (capPort k)=boundaryFace N k := by
  rcases hk with rfl|rfl|rfl <;> exact ⟨by decide,by decide,rfl,rfl⟩

theorem boundary_flag (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (M : W) (hr : RouteValid (Labels.mesh x) M (traversal (Labels.mesh x) M)) (e : W)
    (hd : decode (srcN x) e=true) (k g : Nat) (hk : k=0 ∨ k=1 ∨ k=4) (hg : g<1797) :
    let N := srcN x
    let f := fun z => FwdB2.mfOf (Labels.mesh x) M (Labels.faceInTree x M z)
    ¬PairClasses.SameAsm N e (f (boundaryFace N k)) (f (g+(2*N+1))) →
      decide (k=4)≠inBOf N e g := by
  intro N f hsep heq
  have hn : 0<N := Val.srcN_pos x src hx
  obtain ⟨_,hc,hφ,_⟩ := cap_codes N k hk
  have anchor := exterior_anchor N hn e hd g hg
  rw [←heq] at anchor
  have lead : Reach (Adj (localPairs e)) (capLocal k) (if decide (k=4) then 2 else 0) := by
    rcases hk with rfl|rfl|rfl
    · exact .refl
    · exact reach_symm (adj_symm _) (reach_single (hinge_adjacency e))
    · exact .refl
  apply hsep
  have len := (BodyView.body_faces coeffHeight x src hx _ (Labels.mesh_from_data x src hx)).1
  have fb : boundaryFace N k<nFaces N := by
    rcases hk with rfl|rfl|rfl <;> unfold boundaryFace nFaces <;> simp <;> omega
  have idx : f (boundaryFace N k)=actIdx N (phiN N (capLocal k)) := by
    rw [hφ]
    exact (hr.2.2.2.2.2.2.2.1 _ (by rw [len]; apply BodyView.actIdx_lt; exact fb)).2
  rw [idx]
  change PairClasses.SameAsm N e _ (FwdB2.mfOf (Labels.mesh x) M (exteriorTreeFace x M g))
  rw [exterior_record_id x src hx M hr g hg]
  exact reachable_same_assembly N hn e hd _ _ (by omega) (by omega) (reach_trans lead anchor)

#print axioms boundary_flag
end ConvexUnfolding.SectionK.MixedFaces
