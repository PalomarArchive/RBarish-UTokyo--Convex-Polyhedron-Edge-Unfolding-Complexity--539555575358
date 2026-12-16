module
public import ConvexUnfolding.Nets.Tables.ReliefBaseReflections

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The gradient on an explicitly identified exterior chart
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

private theorem atlas_nondeg (q : Nat) (hq : q<1797) : Nondeg rawPoint (F0 q) := by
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

theorem gradient_at_placement (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (q : Nat) (hq : q<1797) :
    ∀ (j : Fin 7), (∀ k : Fin 3, tableCorner P N e q k=scaledPoint latticeDen (footprintI j.val (Labels.labelAt (F0 q) k))) → capG P H N (layoutOf P N e) q=
      rotateGradient j.val (gradient rawPoint (fun v => H (sh N v)) (F0 q)) := by
  intro j hs
  let L := layoutOf P N e
  let f := F0 q
  let G := gradient rawPoint (fun v => H (sh N v)) f
  let t := lface L q
  let A := fun k : Fin 3 => tableCorner P N e q k
  let w := fun k : Fin 3 => Labels.labelAt f k
  have he (k : Fin 3) : sub2 (A k) (A 0)=rotateGradient j.val (sub2 (rawPoint (w k)) (rawPoint (w 0))) := by
    change sub2 (tableCorner P N e q k) (tableCorner P N e q 0)=_
    rw [hs k,hs 0]
    exact atlas_edge _ _ _
  have hV (k : Fin 3) : dot2 (rotateGradient j.val G) (sub2 (A k) (A 0))=
      nominalHeight P H N e q k-nominalHeight P H N e q 0 := by
    rw [he k,transported_dot,nominal_height_template _ _ _ _ _ hq,nominal_height_template _ _ _ _ _ hq]
    exact gradient_dot_corners rawPoint (fun v => H (sh N v)) f (atlas_nondeg q hq) 0 k.val (by decide) k.isLt
  let c := nominalHeight P H N e q 0-dot2 (rotateGradient j.val G) (A 0)
  have heq (k : Fin 3) : nominalHeight P H N e q k=c+dot2 (rotateGradient j.val G) (A k) := by
    have hv := hV k
    simp only [c,dot2,sub2] at hv ⊢
    grind
  exact gradient_affine (lP P N L) (lH H N L) t (layout_det_ne P N e hP hd q hq) c (rotateGradient j.val G)
    (heq 0) (heq 1) (heq 2)

#print axioms gradient_at_placement
end ConvexUnfolding.SectionK.ReliefPackets
