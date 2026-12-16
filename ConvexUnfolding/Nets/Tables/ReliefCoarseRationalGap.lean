module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseIntegerGap
public import ConvexUnfolding.Polyhedron.DyadicBounds

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Dyadic margins for rational winding certificates
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap
open ConvexUnfolding.SectionC.DyadicBounds

theorem past_integer_floor (D s : Nat) (z : Int) (h : ((D/2^s:Nat):Int)<z) :
    (D:Rat)/power s<(z:Rat) := by
  have hp : 0<(2:Nat)^s := Nat.pow_pos (by decide)
  have hb : D<(D/2^s+1)*2^s :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hb' : (D:Int)<(((D/2^s:Nat):Int)+1)*(((2:Nat)^s:Nat):Int) := by exact_mod_cast hb
  have hl : ((D/2^s:Nat):Int)+1≤z := by omega
  have hn : (0:Int)≤((2:Nat)^s:Nat) := by exact_mod_cast Nat.zero_le ((2:Nat)^s)
  have hh := Int.mul_le_mul_of_nonneg_right hl hn
  have he : (D:Int)<z*(((2:Nat)^s:Nat):Int) := by omega
  apply (Rat.div_lt_iff (power_pos s)).mpr
  unfold power
  exact_mod_cast he

theorem scaled_point_sound (r : Pair) (D s T : Nat) (hD : 0<D) (hT : 1≤T)
    (ht : separated ((D/2^s:Nat):Int) (r.1*(T:Int)+r.2)) :
    let v := ((r.1:Rat)+(r.2:Rat)/(T:Rat))/(D:Rat)
    let e := SectionC.DyadicBounds.radius s/(T:Rat)
    v< -e ∨ e<v := by
  intro v e
  have hTq : (0:Rat)<(T:Rat) := by exact_mod_cast (show 0<T by omega)
  have hDq : (0:Rat)<(D:Rat) := by exact_mod_cast hD
  let z := r.1*(T:Int)+r.2
  change z< -((D/2^s:Nat):Int) ∨ ((D/2^s:Nat):Int)<z at ht
  let den := (D:Rat)*(T:Rat)
  have hd : 0≤den := Rat.le_of_lt (Rat.mul_pos hDq hTq)
  have ve : v*den=(z:Rat) := by
    dsimp only [v,den,z]
    rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt hDq),Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,
      Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt hTq)]
  have ee : e*den=(D:Rat)/power s := by
    dsimp only [e,den,SectionC.DyadicBounds.radius]
    rw [Rat.mul_comm (D:Rat),←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt hTq)]
    simp only [Rat.div_def,Rat.one_mul,Rat.mul_comm]
  rcases ht with ht|ht
  · have hn := past_integer_floor D s (-z) (by omega)
    rw [Rat.intCast_neg] at hn
    left
    apply Rat.lt_of_mul_lt_mul_right _ hd
    rw [ve,Rat.neg_mul,ee]
    grind
  · right
    apply Rat.lt_of_mul_lt_mul_right _ hd
    rw [ee,ve]
    exact past_integer_floor D s z ht

theorem scaled_check_sound (gs : List Generator) (p r : Pair) (D s T : Nat) (hD : 0<D) (hT : 1≤T)
    (hr : Reach gs p r) (hc : check gs p ((D/2^s:Nat):Int)=true) :
    let v := ((r.1:Rat)+(r.2:Rat)/(T:Rat))/(D:Rat)
    let e := SectionC.DyadicBounds.radius s/(T:Rat)
    v< -e ∨ e<v :=
  scaled_point_sound r D s T hD hT (check_sound gs p r _ _ (by exact_mod_cast hT) hr hc)

#print axioms scaled_check_sound
end ConvexUnfolding.SectionK.WindingGap
