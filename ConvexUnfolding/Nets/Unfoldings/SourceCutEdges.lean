module

public import ConvexUnfolding.Nets.Unfoldings.SourceCutWitness

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Retained-edge equalities and compatibility on the source star
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.SourceCut
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
  ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase

noncomputable section

theorem star_tree_compat (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference Ext.coeffHeight x=some o)
    (ord : Nat → Order) (U : Nat → Fin 3 → Point Rat)
    (hord : ∀ f, f≤2*srcN x → ∀ j : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index j)=
        SourceFlat.label (srcN x) f j)
    (hs : FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (Ext.refP o))
      (fun f j => Ext.refH o (SourceFlat.label (srcN x) f j)) 0 (sourceCornerField x mask ord U))
    (rest : Nat → Nat → Nat) (i : Nat) (hi : i<srcN x) (w : Nat)
    (hw : w∈DS.nbS (srcN x) (285+i)) :
    EdgeCompat (Ext.refP o) (treeVertexField x mask U)
      (fun a b => Labels.faceInTree x mask (DS.lfP (srcN x) rest a b)) (285+i) w := by
  let N := srcN x
  let V := sourceCornerField x mask ord U
  let lf := DS.lfP N rest
  obtain ⟨a,b,c,d,_,_,ha,hb,hc,hd⟩ := source_neighbor_corners N rest i hi w hw
  obtain ⟨hL,hR⟩ := DS.lfP_src_face N rest i hi w hw
  have hnd (f : Nat) (hf : f≤2*N) : Nondegenerate (SourceFlat.face N (Ext.refP o) f) := by
    exact Rat.ne_of_gt (SourceFlat.reference_source_positive Ext.coeffHeight x src hx o href f hf)
  have raw : EdgeCompat (Ext.refP o) (sourceU N V) lf (285+i) w :=
    CT.edgeCompat_of_strain (2*N+1) (SourceFlat.face N (Ext.refP o)) (SourceFlat.label N) V
      (Ext.refP o) (Ext.refH o) lf hs (fun f _ j => SourceFlat.corner_face N (Ext.refP o) f j)
      (fun f hf => source_labels_distinct N (Val.srcN_pos x src hx) f (by omega))
      (285+i) w a b c d (by change lf (285+i) w<2*N+1; change lf (285+i) w≤2*N at hL; omega)
      (by change lf w (285+i)<2*N+1; change lf w (285+i)≤2*N at hR; omega)
      ha hb hc hd (source_neighbor_sq N (Ext.refP o) hnd rest i hi w hw)
  have hvalL := tree_source_edge_values x src hx mask hr ord U hord rest i hi w hw _ (Or.inl rfl)
  have hvalR := tree_source_edge_values x src hx mask hr ord U hord rest i hi w hw _ (Or.inr rfl)
  refine ⟨raw.1,?_⟩
  dsimp only
  rw [hvalL.1,hvalL.2,hvalR.1,hvalR.2]
  exact raw.2

theorem star_tree_glued (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hc : check (Labels.mesh x) mask=true)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldGlued (Labels.recordInput x mask).length
      (DeterministicTreeChecker.parent (Labels.recordInput x mask))
      (DeterministicTreeChecker.left (Labels.recordInput x mask))
      (DeterministicTreeChecker.right (Labels.recordInput x mask)) U)
    (rest : Nat → Nat → Nat) (z w : Nat) (hz : 285≤z ∧ z<285+srcN x)
    (hw : w∈DS.nbS (srcN x) z) (hK : ¬MC.Kmask (srcN x) mask z w) :
    let lf := fun a b => Labels.faceInTree x mask (DS.lfP (srcN x) rest a b)
    treeVertexField x mask U (lf z w) z=treeVertexField x mask U (lf w z) z ∧
    treeVertexField x mask U (lf z w) w=treeVertexField x mask U (lf w z) w := by
  have hr := (RT.valid_of_check _ _ hc).2
  obtain ⟨i,he⟩ : ∃ i, z=285+i := ⟨z-285,by omega⟩
  subst z
  have hi : i<srcN x := by omega
  let N := srcN x
  let lab := Labels.labelOfData (Labels.data x)
  let gi := Labels.faceInTree x mask
  let lf := fun a b => gi (DS.lfP N rest a b)
  have hid := Labels.source_label_id x src hx mask rest [285+i]
    (by intro v hv; simpa only [List.mem_singleton.mp hv] using hz)
  have hpair := RT.glue_of_labels N (Labels.mesh x) mask hc lab U hU
    (Labels.tree_labels_distinct x src hx mask hc) lf [285+i] (DS.nbS N) hid (285+i)
    (by simp) w hw hK
  have heq (f : Nat) (hf : f≤2*N) (v : Nat) :
      CT.uOf (RT.labT lab (Labels.mesh x) mask) U (gi f) v=treeVertexField x mask U (gi f) v := by
    have hlt := full_face_tree_lt x src hx mask hr f (by unfold Ext.nFaces; change f≤2*srcN x at hf; omega)
    unfold treeVertexField CT.uOf
    rw [Labels.labT_eq_recordLabel x src hx mask hr _ hlt 0,
      Labels.labT_eq_recordLabel x src hx mask hr _ hlt 1]
  obtain ⟨hL,hR⟩ := DS.lfP_src_face N rest i hi w hw
  dsimp only [lf] at hpair
  simp only [heq _ hL,heq _ hR] at hpair
  exact hpair

#print axioms star_tree_compat
#print axioms star_tree_glued
end
end ConvexUnfolding.SectionJ.Development.SourceCut
