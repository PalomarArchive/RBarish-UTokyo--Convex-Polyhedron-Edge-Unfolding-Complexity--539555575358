module
public import ConvexUnfolding.Nets.Tables.ReliefBaseGradients

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Gradient transport by each of the seven exterior chart maps
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid

set_option maxRecDepth 12000

def colA (j : Nat) := scaledPoint rimMultiplier (rule j).a
def colB (j : Nat) := scaledPoint rimMultiplier (rule j).b
def rotateGradient (j : Nat) (v : Q2) := add2 (scale2 v.1 (colA j)) (scale2 v.2 (colB j))

private theorem ortho_axes : ∀ j : Fin 7, dot2 (colA j.val) (colA j.val)=1 ∧
    dot2 (colA j.val) (colB j.val)=0 ∧ dot2 (colB j.val) (colB j.val)=1 := by decide +kernel

private theorem axis_data : ∀ j : Fin 7,
    [(colA j.val).1,(colA j.val).2,(colB j.val).1,(colB j.val).2].all
      (fun q => decide (q.den∣rimMultiplier ∧ -1≤q ∧ q≤1))=true := by decide +kernel

theorem transported_dot (j : Fin 7) (u v : Q2) :
    dot2 (rotateGradient j.val u) (rotateGradient j.val v)=dot2 u v := by
  obtain ⟨h0,h1,h2⟩ := ortho_axes j
  calc
    _ = u.1*v.1*dot2 (colA j.val) (colA j.val) +
        (u.1*v.2+u.2*v.1)*dot2 (colA j.val) (colB j.val) +
        u.2*v.2*dot2 (colB j.val) (colB j.val) := by
      simp only [rotateGradient,dot2,add2,scale2]
      grind
    _ = _ := by rw [h0,h1,h2]; unfold dot2; grind

theorem rotation_box (j : Fin 7) (D M : Rat) (v : Q2) (h : VectorBox D M v) :
    VectorBox (D*(rimMultiplier:Rat)) (2*M) (rotateGradient j.val v) := by
  have hh := axis_data j
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  have h0 : VectorBox (rimMultiplier:Rat) 1 (colA j.val) :=
    ⟨scalarBox_of_den hh.1.1 hh.1.2,scalarBox_of_den hh.2.1.1 hh.2.1.2⟩
  have h1 : VectorBox (rimMultiplier:Rat) 1 (colB j.val) :=
    ⟨scalarBox_of_den hh.2.2.1.1 hh.2.2.1.2,scalarBox_of_den hh.2.2.2.1 hh.2.2.2.2⟩
  rw [show 2*M=M*1+M*1 by grind]
  exact vector_add (vector_scale h.1 h0) (vector_scale h.2 h1)

theorem atlas_edge (j a b : Nat) :
    sub2 (scaledPoint latticeDen (footprintI j b)) (scaledPoint latticeDen (footprintI j a))=
      rotateGradient j (sub2 (rawPoint b) (rawPoint a)) := by
  apply Prod.ext <;> simp only [footprintI,imageI,scaledPoint,latticeDen,rotateGradient,rawPoint,colA,colB,
    add2,sub2,scale2,Rat.intCast_add,Rat.intCast_mul,Rat.div_def,Rat.inv_mul_rev] <;> grind

private theorem raw_nondeg (q : Nat) (hq : q<1797) : Nondeg rawPoint (F0 q) := by
  have hh := faceOK_at q hq
  change Ext.faceOK q (F0 q)=true at hh
  unfold Ext.faceOK at hh
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,hd⟩ := hh
  unfold Nondeg
  rw [rawPoint_fp _ h0,rawPoint_fp _ h1,rawPoint_fp _ h2]
  by_cases h : q<561
  · simp only [h,ite_true,decide_eq_true_eq] at hd
    exact Rat.ne_of_gt (fpPt_det_pos _ _ _ h0 h1 h2 hd)
  · simp only [h,ite_false,decide_eq_true_eq] at hd
    have hneg := fpPt_det_neg _ _ _ h0 h1 h2 hd
    intro hz
    rw [hz] at hneg
    exact absurd hneg (by decide)

theorem actual_chart_gradient (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (q : Nat) (hq : q<1797) :
    ∃ j : Fin 7, capG P H N (layoutOf P N e) q=
      rotateGradient j.val (gradient rawPoint (fun v => H (sh N v)) (F0 q)) := by
  obtain ⟨j,_,_,hs⟩ := table_corner_placement P N e hP hd q hq
  let L := layoutOf P N e
  let f := F0 q
  let G := gradient rawPoint (fun v => H (sh N v)) f
  let t := lface L q
  let A := fun k : Fin 3 => tableCorner P N e q k
  let w := fun k : Fin 3 => Labels.labelAt f k
  have he (k : Fin 3) : sub2 (A k) (A 0)=rotateGradient j.val (sub2 (rawPoint (w k)) (rawPoint (w 0))) := by
    change sub2 (tableCorner P N e q k) (tableCorner P N e q 0)=_
    rw [(hs k).2,(hs 0).2]
    exact atlas_edge _ _ _
  have hV (k : Fin 3) : dot2 (rotateGradient j.val G) (sub2 (A k) (A 0))=
      nominalHeight P H N e q k-nominalHeight P H N e q 0 := by
    rw [he k,transported_dot,nominal_height_template _ _ _ _ _ hq,nominal_height_template _ _ _ _ _ hq]
    exact gradient_dot_corners rawPoint (fun v => H (sh N v)) f (raw_nondeg q hq) 0 k.val (by decide) k.isLt
  let c := nominalHeight P H N e q 0-dot2 (rotateGradient j.val G) (A 0)
  have heq (k : Fin 3) : nominalHeight P H N e q k=c+dot2 (rotateGradient j.val G) (A k) := by
    have hv := hV k
    simp only [c,dot2,sub2] at hv ⊢
    grind
  refine ⟨j,?_⟩
  exact gradient_affine (lP P N L) (lH H N L) t (layout_det_ne P N e hP hd q hq) c (rotateGradient j.val G)
    (heq 0) (heq 1) (heq 2)

#print axioms actual_chart_gradient
end ConvexUnfolding.SectionK.ReliefPackets
