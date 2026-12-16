module
public import ConvexUnfolding.Nets.TheoremT.ExteriorForwardRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Mandatory root gluing between baseline faces and upper ports

D1 retains the literal exterior edges (0,9) and (1,6). Every glued
corner field therefore agrees at root 0 between faces 137 and 286 and
at root 1 between faces 143 and 281.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.CT ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts

set_option maxRecDepth 10000 in
private theorem required_root_data :
    (0,9)∈required0 ∧ (1,6)∈required0 ∧ extEdgesLit.idxOf (0,9)=4 ∧ extEdgesLit.idxOf (1,6)=16 ∧
    isPortB (E0 4)=false ∧ isPortB (E0 16)=false ∧ I0 4=(137,286) ∧ I0 16=(143,281) ∧
    F0 137=(0,9,78) ∧ F0 286=(2,9,0) ∧ F0 143=(6,1,79) ∧ F0 281=(1,6,2) := by decide +kernel

theorem required_root_fields (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β) (U : Nat → Fin 3 → Point Rat) (ord : Nat → Order) :
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let I := Labels.recordInput x M
    let f := exteriorTreeFace x M
    ExteriorOrderLabels x M ord →
    FieldGlued I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
      (DeterministicTreeChecker.right I) U →
    U (f 137) ((ord 137).index 0)=U (f 286) ((ord 286).index 2) ∧
    U (f 143) ((ord 143).index 1)=U (f 281) ((ord 281).index 0) := by
  intro M I f hord hU
  let N := srcN x
  obtain ⟨w0,w1,k0,k1,n0,n1,i0,i1,t0,t1,t2,t3⟩ := required_root_data
  have he := (forward_mask_parts x src e σ β hfwd).1
  have hr := Labels.forward_route x src hfwd.1 e σ β hfwd.2.1 hfwd.2.2.1 hfwd.2.2.2.1 hfwd.2.2.2.2
  have req : required0.all (bitEdge N e)=true := by
    have hd := hfwd.2.1
    unfold decode at hd
    simp only [Bool.and_eq_true] at hd
    exact hd.1.1.1.1.1.1.1.1.1.2
  have keep (d : Nat × Nat) (z : Nat) (hd : d∈required0) (hz : z<2697) (heq : extEdgesLit.idxOf d=z) :
      M.getD (extPos N z) false=true := by
    have hb := List.all_eq_true.mp req d hd
    rw [bitEdge_eq,heq] at hb
    exact actual_exterior_bit N M e he z hz hb
  let E := fun z => (extFaces N).getD z (0,0,0)
  have a : Labels.labelAt (E (I0 4).1) 0=Labels.labelAt (E (I0 4).2) 2 := by
    rw [i0]
    change Labels.labelAt ((extFaces N).getD 137 _) 0=Labels.labelAt ((extFaces N).getD 286 _) 2
    rw [X1H.extFaces_getD N 137 (by decide),X1H.extFaces_getD N 286 (by decide),t0,t1]
    rfl
  have b : Labels.labelAt (E (I0 16).1) 1=Labels.labelAt (E (I0 16).2) 0 := by
    rw [i1]
    change Labels.labelAt ((extFaces N).getD 143 _) 1=Labels.labelAt ((extFaces N).getD 281 _) 0
    rw [X1H.extFaces_getD N 143 (by decide),X1H.extFaces_getD N 281 (by decide),t2,t3]
    rfl
  have p0 := exterior_order_field_shared x src hfwd.1 M hr U hU ord hord 4 (by decide) n0
    (keep _ 4 w0 (by decide) k0) 0 2 a
  have p1 := exterior_order_field_shared x src hfwd.1 M hr U hU ord hord 16 (by decide) n1
    (keep _ 16 w1 (by decide) k1) 1 0 b
  rw [i0] at p0
  rw [i1] at p1
  exact ⟨p0,p1⟩

#print axioms required_root_fields
end ConvexUnfolding.SectionK.MixedFaces
