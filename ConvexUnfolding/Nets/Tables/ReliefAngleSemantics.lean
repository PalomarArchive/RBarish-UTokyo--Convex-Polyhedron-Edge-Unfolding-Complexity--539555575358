module
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderAll
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeAll
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridSound
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaAll

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The integer angle codes give the sign of the oriented determinant
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI.Ext
set_option maxRecDepth 14000

theorem angle_edge_spec (e : Nat) (he : e<37737) (hv : validFace e=true) :
    angleOf e≤lastAngle ∧ (if forwardPositive e then 0<multiplier e else multiplier e<0) ∧
    edgeDirection e (cornerOf e)=scale2 (multiplier e) (angleFrame (angleOf e)) := by
  have hh := integer_angle_sound e hv relieffacedelta_valid (reliefangleedge_valid e he)
  simpa only [checkEdgeAngle,hv,Bool.not_true,Bool.false_or,decide_eq_true_eq] using hh

theorem angularSlope_strict (i j : Nat) (hij : i<j) (hj : j<lastAngle) : angularSlope i<angularSlope j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hp : j<8819 := by change j+1<8820 at hj; omega
    have step : angularSlope j<angularSlope (j+1) := of_decide_eq_true (numeric_order_sound relieffacedelta_valid j (reliefangleorder_valid j hp))
    by_cases he : i=j
    · subst i; exact step
    · have hp := ih (by omega) (by omega); grind

theorem frame_positive_iff (u v : Nat) (hu : u≤lastAngle) (hv : v≤lastAngle) :
    0<det2 (angleFrame u) (angleFrame v) ↔ u<v := by
  by_cases hU : u=lastAngle
  · by_cases hV : v=lastAngle
    · subst u; subst v
      simp only [angleFrame,ite_true,det2,Rat.zero_mul,Rat.one_mul,Rat.mul_zero,Rat.sub_self]
      constructor <;> intro h <;> grind
    · simp only [angleFrame,hU,hV,ite_true,ite_false,det2,Rat.zero_mul,Rat.one_mul]
      constructor <;> intro h
      · exact False.elim ((show ¬(0:Rat)<0-1 by decide +kernel) h)
      · omega
  · by_cases hV : v=lastAngle
    · simp only [angleFrame,hU,hV,ite_true,ite_false,det2,Rat.one_mul,Rat.mul_zero,Rat.sub_self]
      constructor
      · intro _; omega
      · intro _; decide +kernel
    · simp only [angleFrame,hU,hV,ite_false,det2,Rat.one_mul,Rat.mul_one]
      constructor
      · intro h; by_cases eq : u=v
        · subst v; grind
        · by_cases cmp : u<v
          · exact cmp
          · have hs := angularSlope_strict v u (by omega) (by omega); grind
      · intro h; have hs := angularSlope_strict u v h (by omega); grind

theorem frame_negative_iff (u v : Nat) (hu : u≤lastAngle) (hv : v≤lastAngle) :
    det2 (angleFrame u) (angleFrame v)<0 ↔ v<u := by
  rw [←frame_positive_iff v u hv hu]
  simp only [det2]; grind

theorem frame_zero_iff (u v : Nat) (hu : u≤lastAngle) (hv : v≤lastAngle) :
    det2 (angleFrame u) (angleFrame v)=0 ↔ u=v := by
  have hp := frame_positive_iff u v hu hv
  have hn := frame_negative_iff u v hu hv
  constructor
  · intro he
    have h1 : ¬u<v := fun h => by have hs := hp.mpr h; rw [he] at hs; exact Rat.lt_irrefl hs
    have h2 : ¬v<u := fun h => by have hs := hn.mpr h; rw [he] at hs; exact Rat.lt_irrefl hs
    omega
  · rintro rfl; simp only [det2]; grind

#print axioms frame_positive_iff
end ConvexUnfolding.SectionK.ReliefPackets.Winding
