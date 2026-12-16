module
public import ConvexUnfolding.Nets.Obstruction.MarkedFan
public import ConvexUnfolding.Nets.Labels.ForwardRoute

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Testing the indicator field of one retained corner class turns any identity
of glued fields into an actual identification in the original mesh.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionJ
noncomputable section

theorem identified_of_glued_fields (m : Mesh) (M : List Bool) (hr : RouteValid m M (traversal m M))
    (i j : Nat) (a b : Fin 3)
    (h : let I := CT.trIn m M
      ∀ U : Nat → Fin 3 → Point Rat, FieldGlued I.length (DeterministicTreeChecker.parent I)
        (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) U → U i a=U j b) :
    MeshGlue.MeshIdentified m M (MeshGlue.toMesh (traversal m M) (i,a.val))
      (MeshGlue.toMesh (traversal m M) (j,b.val)) := by
  classical
  let route := traversal m M
  let base := MeshGlue.toMesh route (i,a.val)
  let mark := fun f (k : Fin 3) => MeshGlue.MeshIdentified m M base (MeshGlue.toMesh route (f,k.val))
  let U (f : Nat) (k : Fin 3) : Point Rat := if mark f k then (1,0) else (0,0)
  have same (f g : Nat) (p q : Fin 3) (eqn : MeshGlue.MeshIdentified m M (MeshGlue.toMesh route (f,p.val))
      (MeshGlue.toMesh route (g,q.val))) : U f p=U g q := by
    have iff : mark f p↔mark g q := ⟨fun x => x.trans eqn,fun x => x.trans eqn.symm⟩
    simp only [U,iff]
  have glued : let I := CT.trIn m M
      FieldGlued I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
        (DeterministicTreeChecker.right I) U := by
    intro I f hpos hf
    have ht : f<route.length := by simpa only [I,CT.trIn,records_length,route] using hf
    have links := MeshGlue.hinge_mesh m M route hr f hpos ht
    exact ⟨same _ _ _ _ links.1,same _ _ _ _ links.2⟩
  have eqn := h U glued
  have refl : mark i a := .refl _
  by_cases yes : mark j b
  · exact yes
  · simp only [U,if_pos refl,if_neg yes] at eqn
    exact False.elim ((by decide : ¬((1,0):Point Rat)=(0,0)) eqn)

theorem fan_of_glued_fields (m : Mesh) (M : List Bool) (hm : MeshValid m) (hr : RouteValid m M (traversal m M))
    (i j : Nat) (hi : i<CT.trF m M) (hj : j<CT.trF m M) (a b : Fin 3)
    (h : let I := CT.trIn m M
      ∀ U : Nat → Fin 3 → Point Rat, FieldGlued I.length (DeterministicTreeChecker.parent I)
        (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) U → U i a=U j b) :
    FwdB2.FanT m M i j := by
  let route := traversal m M
  have hf : i<route.length := by simpa only [CT.trF,CT.trIn,records_length,route] using hi
  have hg : j<route.length := by simpa only [CT.trF,CT.trIn,records_length,route] using hj
  have mark := identified_of_glued_fields m M hr i j a b h
  have f := (hr.2.2.2.2.2.2.1 i hf).1
  have g := (hr.2.2.2.2.2.2.1 j hg).1
  let a' := (visitAt route i).order.index a
  let b' := (visitAt route j).order.index b
  have gl := (GluedPart.meshGlueB_iff m M hm _ _ a'.val f g a'.isLt).mpr
    ⟨b'.val,b'.isLt,by simpa only [MeshGlue.toMesh,MeshGlue.fin3_val,route,a',b'] using mark⟩
  have fan := FanGlue.fan_of_marked_corner m M hm hr _ _ f g a' gl
  rw [(hr.2.2.2.2.2.2.1 i hf).2,(hr.2.2.2.2.2.2.1 j hg).2] at fan
  exact fan

#print axioms identified_of_glued_fields
#print axioms fan_of_glued_fields
end
end ConvexUnfolding.SectionK.MixedFaces
