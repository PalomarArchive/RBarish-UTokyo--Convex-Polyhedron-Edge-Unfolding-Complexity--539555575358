module
public import ConvexUnfolding.Nets.Obstruction.SameAssembly
public import ConvexUnfolding.Nets.Strong.Class1
public import ConvexUnfolding.Nets.TheoremT.ExteriorSupportingLine

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Transporting marked contact from an accepted assembly to the full mesh

A matching assembly view inherits the opposite-sided unfolding. Its strong contact test and the map from view gluing to mesh gluing place contact points in the convex hull of the marked mesh corners.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open ConvexUnfolding.SectionH.Reduction.Geometry
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Strong.ClosedContact ConvexUnfolding.SectionI.Strong.MeshGlue
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract (viewMeshA)
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.AssemblyView
noncomputable section

theorem corner_hull_mark (s : Triangle Rat) (k : Fin 3) (hnd : Nondegenerate s)
    (mark : Fin 3 → Bool) (h : InHull s mark (corner s k)) : mark k=true := by
  obtain ⟨a,b,c,_,_,_,sum,pt,weights⟩ := h
  have cyc : oppOrient s k (corner s k)=orient s.a s.b s.c := by
    rcases CP.fin3 k with rfl|rfl|rfl
    · change orient s.b s.c s.a=_; unfold orient; grind only
    · change orient s.c s.a s.b=_; unfold orient; grind only
    · rfl
  cases mk : mark k with
  | true => rfl
  | false =>
    have v := oppOrient_combination s k a b c sum
    rw [←pt,cyc,weights k mk,Rat.zero_mul] at v
    exact False.elim (hnd v)

theorem view_mark_transfer (m : Mesh) (M : W) (hm : MeshValid m)
    (A : List Nat) (R : List (Nat × Nat)) (hb : ∀ a∈A, a<m.faces.length) (hmatches : Restrict.ViewMatches m M A R)
    (checkView : StrongTarget.check (viewMeshA m A R).1 (viewMeshA m A R).2=true)
    (q : Nat → Triangle Rat) (hu : MaskUnfolding m M q) (f g : Nat) (hf : f∈A) (hg : g∈A) (hfg : f≠g) :
    ContactGlued (q f) (q g) (fun c => meshGlueB m M f g c.val) := by
  let v := viewMeshA m A R
  have cv : MaskAdapter.check v.1 v.2=true := (Bool.and_eq_true_iff.mp (StrongTarget.check_eq _ _ ▸ checkView)).1
  have hvm := ((check_correct (K:=Rat) v.1 v.2).mp cv).1
  let P := fun i => q (A.getD i 0)
  have hv : MaskUnfolding v.1 v.2 P := unfolding_on_assembly m M A R hb hmatches q hu
  have dv := mask_disjoint_of_check _ _ cv P hv
  have idx (a : Nat) (ha : a∈A) : A.getD (A.idxOf a) 0=a := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ha)]
    exact List.getElem_idxOf _
  have len := Restrict.view_faces_length m A R
  have i := List.idxOf_lt_length_of_mem hf
  have j := List.idxOf_lt_length_of_mem hg
  have c := Restrict.contact_of_strong v.1 v.2 checkView P hv.1 hv.2.1 dv (A.idxOf f) (A.idxOf g)
    (by rw [len]; exact i) (by rw [len]; exact j)
    (fun h => hfg ((idx f hf).symm.trans ((congrArg (fun z => A.getD z 0) h).trans (idx g hg))))
  change ContactGlued (q (A.getD (A.idxOf f) 0)) (q (A.getD (A.idxOf g) 0)) _ at c
  rw [idx f hf,idx g hg] at c
  intro p hp hp'
  apply Restrict.inHull_mono _ _ _ _ p (c p hp hp')
  intro k hk
  have h := Class1.view_glue_le m M A R hm hvm hmatches hb _ _ k.val i j k.isLt hk
  rwa [idx f hf,idx g hg] at h

#print axioms view_mark_transfer
end
end ConvexUnfolding.SectionK.MixedFaces
