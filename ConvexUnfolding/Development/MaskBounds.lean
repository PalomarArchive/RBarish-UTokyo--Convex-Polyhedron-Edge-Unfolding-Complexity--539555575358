module

public import ConvexUnfolding.Development.MaskEnumeration
public import ConvexUnfolding.Development.MaskIteration

@[expose] public section
namespace ConvexUnfolding.FineGrained.MaskEnumeration
open Complexity SectionF.RegisteredListFold SectionF.RegisteredIteration

/-- The scale in which every phase, including tape simulation, has polynomial cost. -/
def scale (bits : Word) : Nat := bits.length + 2^(width bits).length

theorem le_scale (bits : Word) : bits.length ≤ scale bits := Nat.le_add_right ..

private def tableCap (z : Nat) := 2*z+1+(6*z+1)*z

private theorem cap_poly : PolynomialBound tableCap := by
  exact (((PolynomialBound.constant 2).mul PolynomialBound.identity).add (.constant 1)).add
    ((((PolynomialBound.constant 6).mul PolynomialBound.identity).add (.constant 1)).mul
      PolynomialBound.identity)

def seed (bits : Word) := pairWords bits (encodeList [[]])
def tableOut (bits : Word) := iter grow (width bits).length (seed bits)

private theorem table_cap (bits : Word) (j : Nat) (hj : j ≤ (width bits).length) :
    (iter grow j (seed bits)).length ≤ tableCap (scale bits) := by
  rw [seed, grow_iter, Complexity.pairWords_length, table_size]
  have hp : 2^j ≤ scale bits :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hj) (Nat.le_add_left ..)
  have hj' := Nat.le_trans hj (width_linear bits)
  have hl := le_scale bits
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) hp)

private theorem setup_len (bits : Word) : (setup bits).length ≤ 7 * scale bits + 5 := by
  have hl := le_scale bits
  have he := width_linear bits
  change (pairWords (seed bits) (width bits)).length ≤ _
  have hsingle : (encodeList [[]]).length = 1 := rfl
  simp only [seed, Complexity.pairWords_length, hsingle]
  omega

/-- Registered mask table construction has one fixed tape machine over all input widths. -/
theorem table_clock : ∃ M : Machine, ∃ c k : Nat, ∀ bits, ∃ t tape, t ≤ powerBound c k (scale bits) ∧
    runInput M t (setup bits) = some (true,tape) ∧ tape.output = tableOut bits := by
  obtain ⟨M,c,k,hM⟩ := iteratePair_clock grow grow_reg
  have hsize := (((PolynomialBound.constant 7).mul PolynomialBound.identity).add (.constant 5)).add cap_poly
  obtain ⟨c',k',h⟩ := (PolynomialBound.power c k).comp hsize
  refine ⟨M,c',k',?_⟩
  intro bits
  obtain ⟨t,u,ht,hr,ho⟩ := hM (seed bits) (width bits) (tableCap (scale bits)) (table_cap bits)
  exact ⟨t,u,Nat.le_trans ht (Nat.le_trans (powerBound_mono c k (Nat.add_le_add_right (setup_len bits) _))
    (h (scale bits))),hr,ho⟩

theorem finish_clock {V} (hV : PolyTime V) :
    ∃ M : Machine, ∃ c k : Nat, ∀ bits, ∃ t tape, t ≤ powerBound c k (scale bits) ∧
      runInput M t (tableOut bits) = some (true,tape) ∧ tape.output = run V bits := by
  obtain ⟨M,c,k,hM⟩ := finish_reg hV
  obtain ⟨c',k',h⟩ := (PolynomialBound.power c k).comp cap_poly
  refine ⟨M,c',k',?_⟩
  intro bits
  obtain ⟨t,u,ht,hr,ho⟩ := hM (tableOut bits)
  exact ⟨t,u,Nat.le_trans ht (Nat.le_trans (powerBound_mono c k (table_cap bits _ (Nat.le_refl _)))
    (h (scale bits))),hr,ho⟩

def edgeBudget (L : Nat) : Nat := 12*L / (L.log2+1)

/-- Literal length-only time bound, valid also on malformed words. -/
def enumClock (c k L : Nat) := c * (L+2)^k * 2^(k*edgeBudget L)

theorem scale_bound (c k : Nat) (bits : Word) :
    powerBound c k (scale bits) ≤ enumClock c k bits.length := by
  let e := edgeBudget bits.length
  have h : 2^(width bits).length ≤ 2^e := Nat.pow_le_pow_right (by decide) (width_budget bits)
  have hp : 1 ≤ 2^e := Nat.two_pow_pos _
  have hL : bits.length ≤ bits.length*2^e := by simpa using Nat.mul_le_mul_left bits.length hp
  have hh : scale bits+1 ≤ (bits.length+2)*2^e := by
    simp only [scale, Nat.add_mul]; omega
  have hh' := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hh k)
  unfold enumClock
  rw [Nat.mul_comm k (edgeBudget bits.length), Nat.pow_mul]
  simpa only [powerBound_eq, Nat.mul_pow, Nat.mul_assoc, e] using hh'

end ConvexUnfolding.FineGrained.MaskEnumeration
