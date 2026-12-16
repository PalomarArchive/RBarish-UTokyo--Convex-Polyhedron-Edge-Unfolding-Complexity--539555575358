module

public import ConvexUnfolding.Development.MaskBounds
public import ConvexUnfolding.Bounds.ExponentSeparation

/-! Absorb every polynomial factor in the enumeration clock into the
length-only exponent O(L/log L), including the constant and empty inputs. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained

/-- The floor of a constant multiple of (L+1)/(1+floor(log₂ L)). -/
def bitRate (A L : Nat) := A*(L+1)/(L.log2+1)

theorem bitRate_sublinear (A : Nat) : SublinearExponent (bitRate A) := by
  intro k
  refine ⟨2^(2*k*A),fun n hn => ?_⟩
  have hn' : 0 < n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have hlog := (Nat.le_log2 (Nat.ne_of_gt hn')).mpr hn
  have he : bitRate A n*(n.log2+1) ≤ A*(n+1) := Nat.div_mul_le_self .. 
  apply Nat.le_of_mul_le_mul_right (c:=n.log2+1) _ (Nat.succ_pos _)
  calc
    k*bitRate A n*(n.log2+1) ≤ k*(A*(n+1)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ he
    _ ≤ (2*k*A)*n := by
      have h := Nat.mul_le_mul_left (k*A) (show n+1 ≤ 2*n by omega)
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
    _ ≤ n*(n.log2+1) := by
      rw [Nat.mul_comm n]; exact Nat.mul_le_mul_right _ (by omega)

/-- The actual enumeration clock is bounded by a pure exponential with
sublinear length exponent, with all preprocessing and polynomial overhead included. -/
theorem enumClock_le_bitRate (c k : Nat) :
    ∃ A : Nat, ∀ L, MaskEnumeration.enumClock c k L ≤ 2^(bitRate A L) := by
  obtain ⟨D,hD⟩ := ScaledClock.logPowerLinear 2
  refine ⟨c+k*D+k*12, fun L => ?_⟩
  let j := (L+2).log2+1
  let d := L.log2+1
  let e := MaskEnumeration.edgeBudget L
  have hd : d ≤ j := by
    apply Nat.add_le_add_right
    by_cases hz : L = 0
    · simp [hz,Nat.log2_zero]
    · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le hz) (by omega))
  have hd' : d ≤ L+1 := Nat.add_le_add_right (Nat.log2_le_self _) _
  have hpoly : (j*k)*d ≤ k*(D*(L+1)) := by
    have hj : j*d ≤ D*(L+1) := Nat.le_trans (Nat.mul_le_mul_left j hd)
      (by simpa only [j,Nat.pow_two] using hD L)
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using (Nat.mul_le_mul_left k hj)
  have he : e*d ≤ 12*L := Nat.div_mul_le_self ..
  have hedge : (k*e)*d ≤ (k*12)*(L+1) := by
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans he (Nat.mul_le_mul_left _ (by omega)))
  have htotal : c+j*k+k*e ≤ bitRate (c+k*D+k*12) L := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos L.log2)).mpr
    change (c+j*k+k*e)*d ≤ _
    rw [Nat.add_mul,Nat.add_mul, Nat.add_mul (c+k*D) (k*12), Nat.add_mul c (k*D)]
    rw [Nat.mul_assoc (k) D]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left c hd') hpoly) hedge
  have hp : (L+2)^k ≤ (2^j)^k := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) k
  calc
    MaskEnumeration.enumClock c k L ≤ (2^c*(2^j)^k)*2^(k*e) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) hp)
    _ = 2^(c+j*k+k*e) := by rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
    _ ≤ 2^(bitRate (c+k*D+k*12) L) := Nat.pow_le_pow_right (by decide) htotal

#print axioms enumClock_le_bitRate
#print axioms bitRate_sublinear
end ConvexUnfolding.FineGrained
