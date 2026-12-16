module
public import ConvexUnfolding.Nets.Tables.ReliefContactPagedProof
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verified integer directions and order on the common footprint lattice
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.ExteriorAtlas
def integerRay (e : Nat) : Int × Int :=
  let k := cornerOf e
  let p := footprintI (sheetOf e) (label (faceOf e) k)
  let q := footprintI (sheetOf e) (label (faceOf e) ((k+1)%3))
  (p.1-q.1,p.2-q.2)
private theorem numericRay_eq (h : ∀ u : Nat, u<5391 → deltaCheck u=true) (e : Nat) :
    numericRay e=integerRay e := by
  have hf : faceOf e<1797 := Nat.mod_lt _ (by decide)
  have hk : cornerOf e<3 := Nat.mod_lt _ (by decide)
  let ix := 3*faceOf e+cornerOf e
  have hi : ix<5391 := by dsimp only [ix]; omega
  have H : cachedDelta ix=sourceDelta ix := beq_iff_eq.mp (h ix hi)
  have ff : ix/3=faceOf e := by dsimp only [ix]; omega
  have kk : ix%3=cornerOf e := by dsimp only [ix]; omega
  unfold numericRay
  rw [show 3*faceOf e+cornerOf e=ix from rfl,H]
  apply Prod.ext <;> simp only [sourceDelta,ff,kk,integerRay,footprintI,imageI] <;> grind

open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionK.ExteriorGrid

private theorem ray_coordinates (e : Nat) :
    latticeDen*(edgeDirection e (cornerOf e)).1=((integerRay e).1:Rat) ∧
    latticeDen*(edgeDirection e (cornerOf e)).2=((integerRay e).2:Rat) := by
  have hD : latticeDen≠0 := by decide +kernel
  have h := Rat.mul_inv_cancel latticeDen hD
  simp only [edgeDirection,integerRay,trianglePoint,placedPoint,scaledPoint,sub2,Rat.intCast_sub,Rat.div_def]
  constructor <;> grind

private theorem signed_ray (q : Rat) (z : Int) (b : Bool)
    (h : latticeDen*q=(z:Rat)) (hs : if b then 0<z else z<0) :
    if b then 0<q else q<0 := by
  have hD : 0<latticeDen := by decide +kernel
  cases b with
  | true =>
    change 0<z at hs
    exact (Rat.mul_pos_iff_of_pos_left hD).mp (h ▸ Rat.intCast_pos.mpr hs)
  | false =>
    change z<0 at hs
    have hq : (z:Rat)<0 := by exact_mod_cast hs
    exact (Rat.mul_neg_iff_of_pos_left hD).mp (h ▸ hq)

private theorem proportional_y (x y a b D : Rat) (hD : D≠0)
    (ha : a≠0) (h : (D*y)*(D*a)=(D*x)*(D*b)) : y=x*(b/a) := by
  have hi := Rat.mul_inv_cancel D hD
  have ai := Rat.mul_inv_cancel a ha
  have h1 : y*a=x*b := by
    have h2 := congrArg (fun v : Rat => v*(D⁻¹*D⁻¹)) h
    grind
  have h2 := congrArg (fun v : Rat => v*a⁻¹) h1
  simp only [Rat.div_def]
  grind

theorem integer_angle_sound (e : Nat) (hv : validFace e=true) (deltas : ∀ i : Nat, i<5391 → deltaCheck i=true) (h : numericAngleCheck e=true) :
    checkEdgeAngle e=true := by
  simp only [numericAngleCheck,numericRay_eq deltas,hv,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    quickAngle_eq,quickPositive_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hbound,hp⟩,hc⟩ := h
  simp only [checkEdgeAngle,hv,Bool.not_true,Bool.false_or,decide_eq_true_eq]
  refine ⟨hbound,?_,?_⟩
  · by_cases he : angleOf e=lastAngle
    · simp only [he,beq_self_eq_true,ite_true] at hp
      split at hp <;> rename_i hb
      · have p := signed_ray _ _ true (ray_coordinates e).2 (of_decide_eq_true hp)
        simp only [hb,he,multiplier,ite_true] at *; exact p
      · have p := signed_ray _ _ false (ray_coordinates e).2 (of_decide_eq_true hp)
        simp only [hb,he,multiplier,ite_true] at *; exact p
    · have bit : (angleOf e==lastAngle)=false := by simp [he]
      simp only [bit,Bool.false_eq_true,ite_false] at hp
      split at hp <;> rename_i hb
      · have p := signed_ray _ _ true (ray_coordinates e).1 (of_decide_eq_true hp)
        simp only [hb,he,multiplier,ite_false,ite_true] at *; exact p
      · have p := signed_ray _ _ false (ray_coordinates e).1 (of_decide_eq_true hp)
        simp only [hb,he,multiplier,ite_false] at *; exact p
  · by_cases he : angleOf e=lastAngle
    · simp only [he,beq_self_eq_true,ite_true,beq_iff_eq] at hc
      have hxy := (ray_coordinates e).1
      have hD : latticeDen≠0 := by decide +kernel
      rw [hc] at hxy
      have hz : (edgeDirection e (cornerOf e)).1=0 :=
        (Rat.mul_eq_zero.mp hxy).resolve_left hD
      apply Prod.ext <;> simp only [multiplier,angleFrame,he,ite_true,scale2,Rat.mul_zero,Rat.mul_one,hz]
    · have bit : (angleOf e==lastAngle)=false := by simp [he]
      simp only [bit,Bool.false_eq_true,ite_false,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hc
      let v := packed angleRepresentatives 16 (angleOf e)
      let d := edgeDirection e (cornerOf e)
      let q := edgeDirection v (cornerOf v)
      have g := ray_coordinates e
      have g' := ray_coordinates v
      have qnz : q.1≠0 := by
        intro hz
        change (edgeDirection v (cornerOf v)).1=0 at hz
        have eq := g'.1
        rw [hz,Rat.mul_zero] at eq
        have qz : (integerRay v).1=0 := by exact_mod_cast eq.symm
        exact hc.1 qz
      have cross : ((integerRay e).2:Rat)*((integerRay v).1:Rat) =
          ((integerRay e).1:Rat)*((integerRay v).2:Rat) := by
        exact_mod_cast hc.2
      rw [←g.2,←g'.1,←g.1,←g'.2] at cross
      have yy := proportional_y d.1 d.2 q.1 q.2 latticeDen (by decide +kernel) qnz cross
      apply Prod.ext
      · simp only [multiplier,angleFrame,he,ite_false,scale2,Rat.mul_one]
      · simpa only [multiplier,angleFrame,he,ite_false,scale2,angularSlope] using yy

private theorem slope_mul_x (deltas : ∀ i : Nat, i<5391 → deltaCheck i=true)
    (i : Nat) (hx : 0<(positiveRay i).1) :
    angularSlope i*((positiveRay i).1:Rat)=((positiveRay i).2:Rat) := by
  let e := fixedRepresentative i
  let q := edgeDirection e (cornerOf e)
  have hn : (integerRay e).1≠0 := by
    intro hz
    change (integerRay (fixedRepresentative i)).1=0 at hz
    simp only [positiveRay,numericRay_eq deltas,hz,Int.lt_irrefl,ite_false] at hx
  have g := ray_coordinates e
  have qn : q.1≠0 := by
    intro h
    change (edgeDirection e (cornerOf e)).1=0 at h
    have eq := g.1
    rw [h,Rat.mul_zero] at eq
    have hz : (integerRay e).1=0 := by exact_mod_cast eq.symm
    exact hn hz
  have c := Rat.div_mul_cancel (a:=q.2) qn
  have h : angularSlope i*((integerRay e).1:Rat)=((integerRay e).2:Rat) := by
    change (q.2/q.1)*((integerRay e).1:Rat)=((integerRay e).2:Rat)
    rw [←g.1,←g.2]
    change q.2/q.1*(latticeDen*q.1)=latticeDen*q.2
    grind
  simp only [positiveRay,numericRay_eq deltas]
  split
  · simp only [Rat.intCast_neg]
    change angularSlope i*(-((integerRay e).1:Rat))= -((integerRay e).2:Rat)
    grind
  · exact h

theorem numeric_order_sound (deltas : ∀ i : Nat, i<5391 → deltaCheck i=true)
    (i : Nat) (hc : numericOrderCheck i=true) : checkAngleOrder i=true := by
  obtain ⟨pa,pb,cross⟩ := of_decide_eq_true hc
  have ha := slope_mul_x deltas i pa
  have hb := slope_mul_x deltas (i+1) pb
  have hh : ((positiveRay i).2:Rat)*((positiveRay (i+1)).1:Rat) <
      ((positiveRay (i+1)).2:Rat)*((positiveRay i).1:Rat) := by exact_mod_cast cross
  rw [←ha,←hb] at hh
  have h1 : angularSlope i*((positiveRay i).1:Rat)*((positiveRay (i+1)).1:Rat) <
      angularSlope (i+1)*((positiveRay i).1:Rat)*((positiveRay (i+1)).1:Rat) := by
    simpa only [Rat.mul_assoc,Rat.mul_comm ((positiveRay (i+1)).1:Rat) ((positiveRay i).1:Rat)] using hh
  exact decide_eq_true ((Rat.mul_lt_mul_right (Rat.intCast_pos.mpr pa)).mp
    ((Rat.mul_lt_mul_right (Rat.intCast_pos.mpr pb)).mp h1))

#print axioms numeric_order_sound

#print axioms integer_angle_sound
end ConvexUnfolding.SectionK.ReliefPackets.Winding
