module
public import ConvexUnfolding.Nets.Obstruction.MixedLowerLeaf
public import ConvexUnfolding.Nets.Obstruction.MixedLowerPort
public import ConvexUnfolding.Nets.Obstruction.MixedLowerAxis
public import ConvexUnfolding.Nets.Obstruction.MixedRetainedMarks
public import ConvexUnfolding.Nets.TheoremT.MixedUpperReference
public import ConvexUnfolding.Nets.TheoremT.MixedActualRootView

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Both exceptional lower baseline faces have a strictly paid root derivative
against every source side. Moving up the source from the bottom can only
increase this signed projection.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts ConvexUnfolding.SectionK.SourceSpokes
open ConvexUnfolding.SectionK.RootHelpers ConvexUnfolding.SectionK.RootCutGeometry ConvexUnfolding.SectionK.SourcePairs
open ConvexUnfolding.SectionC.SourcePlacement ConvexUnfolding.SectionC.SourceMassBounds ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionB.FiniteSchedule
noncomputable section

private theorem view_upper_strain {x e M X C Γ} (v : RootView x e M X C Γ) :
    let P := refP v.o
    let H := refH v.o
    let N := srcN x
    let Z := exteriorFrameField v.s v.t x M v.ordE v.U
    UpperStrain N P H (upperVertexField N Z) := by
  intro P H N Z f hf a b
  have h := v.exteriorStrain f (by omega) a b
  have height (k : Fin 3) : nominalHeight P H N e f k=H (upperLabel N f k) :=
    (table_height_original P H N e f (by omega) k).trans (congrArg H (upper_label_corners N f (by omega) k))
  have pos (k : Fin 3) : corner (nominalLayout P N e f) k=P (upperLabel N f k) :=
    (upper_nominal_corner P N e f hf k).trans (congrArg P (upper_label_corners N f (by omega) k))
  change 2*dot (sub (corner (nominalLayout P N e f) b) (corner (nominalLayout P N e f) a))
    (sub (Z f b) (Z f a))+0*_= (nominalHeight P H N e f b-nominalHeight P H N e f a)*(nominalHeight P H N e f b-nominalHeight P H N e f a) at h
  simpa only [height,pos,Rat.zero_mul,Rat.add_zero,upper_vertex_corner N Z f (by omega)] using h

private def upperK (r : Nat) : Fin 3 := if r=0 then 0 else 1

private theorem leaf_links (r N : Nat) (hr : r<2) :
    let c := L43.baseOf r
    upperBaseline r<1797 ∧ lowerFace r<1797 ∧ upperLabel N (upperBaseline r) (upperK r)=r ∧ upperLabel N (lowerFace r) (lowerK r)=r ∧
      (if r=0 then DF.lfE r c=lowerFace r ∧ DF.lfE c r=upperBaseline r else DF.lfE r c=upperBaseline r ∧ DF.lfE c r=lowerFace r) := by
  intro c
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  all_goals refine ⟨by decide,by decide,?_,?_,by decide +kernel⟩
  all_goals unfold upperLabel; first | exact sourceShift_small N 0 (by decide) | exact sourceShift_small N 1 (by decide)

set_option maxHeartbeats 1800000 in
private theorem leaf_upper_jump {x e σ β X C Γ} (src : BinarySource.Source)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (v : RootView x e (FwdC.fwd (Labels.mesh x) x e σ β) X C Γ)
    (r : Nat) (hr : r<2) :
    let N := srcN x
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let S := sourceFrameField v.s v.t x M v.ordS v.U
    let Z := exteriorFrameField v.s v.t x M v.ordE v.U
    (nuC*(ReliefSelection.baselineLoad r:Rat)+ReliefSelection.eta (srcT x)/2)*lowerLeafDot r ≤
      rootSign r*det (lowerDirection r) (sub (S r (lowerK r)) (Z (lowerFace r) (lowerK r))) := by
  intro N M S Z
  let P := refP v.o
  let c := L43.baseOf r
  let u := upperVertexField N Z
  let q := lowerDirection r
  have eqn := baseline_leaf_row x src e σ β hf v.ordE v.U v.s v.t v.o v.reference r hr q v.eorder v.glued (view_upper_strain v)
  have hc : c<285 := by rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> decide +kernel
  have hp := RG4.refP_pt coeffHeight x src hf.1 v.o v.reference r (by omega)
  have hpc := RG4.refP_pt coeffHeight x src hf.1 v.o v.reference c hc
  change det q (sub (u (DF.lfE r c) r) (u (DF.lfE c r) r))=_*dot q (sub (refP v.o r) (refP v.o c)) at eqn
  rw [hp,hpc] at eqn
  have low := lower_baseline_projection r (srcT x) hr (ReliefSelection.Programs.srcT_pos hf.1)
  obtain ⟨hu,hl,ku,kl,side⟩ := leaf_links r N hr
  have eu : u (upperBaseline r) r=Z (upperBaseline r) (upperK r) := by
    simpa only [ku] using upper_vertex_corner N Z _ hu (upperK r)
  have el : u (lowerFace r) r=Z (lowerFace r) (lowerK r) := by
    simpa only [kl] using upper_vertex_corner N Z _ hl (lowerK r)
  have ports := port_root_field x src e σ β hf v.ordS v.ordE v.U v.sorder v.eorder v.glued
  have req := required_root_fields x src e σ β hf v.U v.ordE v.eorder v.glued
  have glued : S r (lowerK r)=Z (upperBaseline r) (upperK r) := by
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact congrArg (pullVector v.s v.t) (ports.1.trans req.1.symm)
    · exact congrArg (pullVector v.s v.t) (ports.2.trans req.2.symm)
  rw [glued]
  by_cases h : r=0
  · rw [ite_eq_left h] at side
    rw [side.1,side.2,eu,el] at eqn
    rw [rootSign,ite_eq_left h,Rat.one_mul]
    change _≤det q _
    have swap (a b : Q2) : det q (sub a b)= -det q (sub b a) := by unfold det sub; grind only
    rw [swap,eqn,Rat.neg_mul,Rat.neg_neg]; exact low
  · rw [ite_eq_right h] at side
    rw [side.1,side.2,eu,el] at eqn
    rw [rootSign,ite_eq_right h,Rat.neg_mul,Rat.one_mul]
    change _≤ -det q _
    rw [eqn,Rat.neg_mul,Rat.neg_neg]; exact low

private theorem retained_walk_projection {x e σ β X C Γ} (src : BinarySource.Source)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (v : RootView x e (FwdC.fwd (Labels.mesh x) x e σ β) X C Γ)
    (r i : Nat) (hr : r<2) (hi : i≤srcN x) (k : Fin 3) (hk : SourceFlat.label (srcN x) (sideFace (srcN x) r i) k=r) :
    let N := srcN x
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let S := sourceFrameField v.s v.t x M v.ordS v.U
    0≤rootSign r*det (lowerDirection r) (sub (S (sideFace N r i) k) (S (2*N) (upperK r))) := by
  intro N M S
  let f := sideFace N r i
  let d := lowerDirection r
  have hn := Val.srcN_pos x src hf.1
  have last : sideFace N r N=2*N := by simp [sideFace]
  have kN : SourceFlat.label N (sideFace N r N) (upperK r)=r := by
    rw [last,SourceFlat.label,SourceFlat.gen_base N hn]
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> rfl
  have hroot : refP v.o r=rootPoint r := by
    obtain ⟨a,b,_⟩ := SourceFlat.reference_roots coeffHeight x src hf.1 v.o v.reference
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> assumption
  have dotpos (j : Nat) (hj : j<N) : 0≤dot d (sub (refP v.o (285+j)) (refP v.o r)) := by
    obtain ⟨y,eq,hy,_⟩ := reference_column_bound x src hf.1 v.o v.reference j hj
    rw [eq,hroot]
    have hy' := Rat.mul_nonneg (show 0≤centerY/2 by decide +kernel) (Rat.le_of_lt hy)
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> simp only [d,lowerDirection,rootSign,rootPoint,ite_true,show ¬(1:Nat)=0 by decide,ite_false,sub,dot] <;> grind only
  rcases v.walk_marked src hf r i N hr hi (Nat.le_refl _) k (upperK r) hk kN d 0 Rat.le_refl dotpos with a|bound
  · have route := Labels.forward_route x src hf.1 e σ β hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
    have h := retained_root_fields x src hf.1 M route v.U v.glued v.ordS v.sorder r i N hr hi (Nat.le_refl _) k (upperK r) hk kN a.1
    have eq := congrArg (pullVector v.s v.t) h
    change S f k=S (sideFace N r N) (upperK r) at eq
    rw [last] at eq
    change 0≤rootSign r*det d (sub (S f k) (S (2*N) (upperK r)))
    rw [eq]; simp only [det,sub,Rat.sub_self,Rat.mul_zero]; exact Rat.le_refl
  · have hb : f≤2*N := by unfold f sideFace; split <;> omega
    have good (j : Nat) (hj : j≤2*N) (a : Fin 3) : v.F j a=S j a := by
      change pullVector v.s v.t (v.U (Labels.faceInTree x M j) ((rawOrder N v.ordS v.ordE j).index a))=_
      rw [rawOrder,ite_eq_left hj]; rfl
    rw [last,good (sideFace N r i) hb,good (2*N) (Nat.le_refl _)] at bound
    simpa only [Rat.zero_mul] using bound

theorem lower_derivative_paid {x e σ β X C Γ} (src : BinarySource.Source)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (v : RootView x e (FwdC.fwd (Labels.mesh x) x e σ β) X C Γ)
    (r i : Nat) (hr : r<2) (hi : i≤srcN x) (k : Fin 3) (hk : SourceFlat.label (srcN x) (sideFace (srcN x) r i) k=r) :
    let N := srcN x
    let f := sideFace N r i
    let g := lowerFace r+(2*N+1)
    rowGap x≤leafScale r*(rootSign r*det (lowerDirection r) (sub (v.F f k) (v.F g (lowerK r)))) := by
  intro N f g
  let M := FwdC.fwd (Labels.mesh x) x e σ β
  let S := sourceFrameField v.s v.t x M v.ordS v.U
  let Z := exteriorFrameField v.s v.t x M v.ordE v.U
  let q := lowerDirection r
  have pos := leaf_upper_jump src hf v r hr
  have cap := actual_source_cap_projection x src e σ β hf v.ordS v.U v.s v.t v.o v.reference r hr v.sorder v.glued v.strain
  have walk := retained_walk_projection src hf v r i hr hi k hk
  let η := ReliefSelection.eta (srcT x)
  let D := lowerLeafDot r
  let ν := nuC*(ReliefSelection.baselineLoad r:Rat)
  let E := massBudget (srcT x) (compressionBits (coeffHeight x))
  have ht := ReliefSelection.Programs.srcT_pos hf.1
  have err := lower_error_reserve (srcT x) (compressionBits (coeffHeight x)) ht
  let proj := fun p : Q2 => rootSign r*det q p
  have addproj (a b c d : Q2) : proj (sub a d)=proj (sub a b)-proj (sub c b)+proj (sub c d) := by unfold proj det sub; grind only
  change (ν+η/2)*D≤proj (sub (S r (lowerK r)) (Z (lowerFace r) (lowerK r))) at pos
  change proj (sub (S r (lowerK r)) (S (2*N) (upperK r)))≤ν*D+124*E at cap
  change 0≤proj (sub (S f k) (S (2*N) (upperK r))) at walk
  change 124*E≤η/16 at err
  have hη : 0≤η := by
    unfold η ReliefSelection.eta; rw [Rat.div_def]; exact Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by decide) (Rat.natCast_pos.mpr ht))))
  have Dmin := (lower_root_constants r hr).1
  have bound := Rat.mul_le_mul_of_nonneg_right Dmin hη
  have paid : η/16≤proj (sub (S f k) (Z (lowerFace r) (lowerK r))) := by rw [addproj _ (S (2*N) (upperK r)) (S r (lowerK r))]; change 1/4≤D at Dmin; change (1/4)*η≤D*η at bound; grind only
  have sc := lower_scale_paid r hr
  have sc0 : 0≤leafScale r := Rat.le_trans (by decide +kernel : 0≤1/power 300) sc
  have step1 := Rat.mul_le_mul_of_nonneg_right sc (show 0≤η/16 by grind only)
  have step2 := Rat.mul_le_mul_of_nonneg_left paid sc0
  have small := lower_scaled_reserve (rowGapExponent (coeffHeight x)) (compressionBits (coeffHeight x)) N (srcT x) ht
  have fs : f≤2*N := by dsimp [f,sideFace]; split <;> omega
  have ge : ¬g≤2*N := by dsimp [g]; omega
  have sub : g-(2*N+1)=lowerFace r := Nat.add_sub_cancel _ _
  have rawF : v.F f k=S f k := by change pullVector _ _ (v.U _ ((rawOrder N v.ordS v.ordE f).index k))=_; rw [rawOrder,ite_eq_left fs]; rfl
  have rawG : v.F g (lowerK r)=Z (lowerFace r) (lowerK r) := by change pullVector _ _ (v.U _ ((rawOrder N v.ordS v.ordE g).index _))=_; rw [rawOrder,ite_eq_right ge,sub]; rfl
  rw [rawF,rawG]
  exact Rat.le_trans small (Rat.le_trans step1 step2)

#print axioms lower_derivative_paid
end
end ConvexUnfolding.SectionK.MixedFaces
