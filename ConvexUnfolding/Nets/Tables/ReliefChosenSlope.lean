module
public import ConvexUnfolding.Nets.Tables.ReliefChartGradient
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopes
public import ConvexUnfolding.Nets.TheoremT.ExteriorHingeEndpoint

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The actual gradient in the chosen chart for an arbitrary lifted profile
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid

theorem chart_gradient_exact (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N) (hd : decode N e=true)
    (f : Nat) (hf : f<1797) (j : Fin 7) (hj : j.val=6 ↔ f<561)
    (hc : ∀ k : Fin 3, tableCorner P N e f k=imageQ j.val (fpPt (Labels.labelAt (F0 f) k))) (K : Nat → Rat) :
    capG P (templateLift N K) N (layoutOf P N e) f=rotateGradient j.val (gradient rawPoint K (F0 f)) := by
  have placed (k : Fin 3) : tableCorner P N e f k=scaledPoint latticeDen (footprintI j.val (Labels.labelAt (F0 f) k)) :=
    (hc k).trans (relative_image j _ (slot_label_bound (face_slot j f hf hj k))).symm
  have he := gradient_at_placement P (templateLift N K) N e hP hd f hf j placed
  rwa [show (fun v => templateLift N K (sh N v))=K from funext (templateLift_shift N K)] at he

theorem chart_slope_exact (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N) (hd : decode N e=true)
    (f : Nat) (hf : f<1797) (j : Fin 7) (hj : j.val=6 ↔ f<561)
    (hc : ∀ k : Fin 3, tableCorner P N e f k=imageQ j.val (fpPt (Labels.labelAt (F0 f) k)))
    (b : Nat) (hb : b<4) : capG P (templateLift N (basicHeight b)) N (layoutOf P N e) f=slope j.val f b := by
  have hm : matchesSheet j.val f=true := by
    unfold matchesSheet; apply _root_.decide_eq_true; have := j.isLt; omega
  rw [slope_bind _ _ _ j.isLt hf hb hm]
  exact chart_gradient_exact P N e hP hd f hf j hj hc (basicHeight b)

#print axioms chart_slope_exact
end ConvexUnfolding.SectionK.ReliefPackets.Winding
