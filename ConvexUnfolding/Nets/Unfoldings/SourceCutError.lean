module

public import ConvexUnfolding.Nets.Unfoldings.SourceCutExponent
public import ConvexUnfolding.Polyhedron.DyadicBounds
public import ConvexUnfolding.Polyhedron.Source.SourcePrecisionBudget

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The side error at the bad-block scale

If the first-order numerator is in its tree-radius box, the scheduled
squeeze factor makes its absolute side threshold smaller than
(2^{-1200-2L}/(N^2T^3)). All polynomial and exponential parameters
remain symbolic.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.SourceCut
open ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionI.Fib

private theorem nat_bit_box (n : Nat) : (n : Rat) ≤ power (bitLength n) := by
  have h := Rat.natCast_le_natCast.mpr (Nat.le_of_lt (HSchedule.lt_two_pow_bitLength n))
  simpa only [Rat.natCast_pow,Rat.natCast_ofNat,power] using h

private theorem mul_box {u v : Rat} {e f : Nat} (hu : u≤power e) (hv : v≤power f) (hv0 : 0≤v) :
    u*v ≤ power (e+f) := by
  rw [power_add]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hu hv0)
    (Rat.mul_le_mul_of_nonneg_left hv (power_nonneg _))

private theorem cut_denominator_box (N T L : Nat) :
    power (1200+2*L)*((N:Rat)*N)*((T:Rat)*T*T) ≤
        power (1200+2*L+2*bitLength N+3*bitLength T) := by
  have hn := nat_bit_box N
  have ht := nat_bit_box T
  have hn0 : 0≤(N:Rat) := Rat.natCast_nonneg
  have ht0 : 0≤(T:Rat) := Rat.natCast_nonneg
  have hn2 := mul_box hn hn hn0
  have ht3 := mul_box (mul_box ht ht ht0) ht ht0
  have hpow : power (1200+2*L) ≤ power (1200+2*L) := Rat.le_refl
  have h := mul_box (mul_box hpow hn2 (Rat.mul_nonneg hn0 hn0)) ht3
    (Rat.mul_nonneg (Rat.mul_nonneg ht0 ht0) ht0)
  rw [show 1200+2*L+2*bitLength N+3*bitLength T =
    (1200+2*L+(bitLength N+bitLength N))+((bitLength T+bitLength T)+bitLength T) by omega]
  exact h

theorem scheduled_cut_error (N T H A A0 Cv Cp : Nat) (hcv : Cp≤Cv) (hn : 0<N) (ht : 0<T)
    (X Γ : Rat) (hX : X≤power (62+22*Cp+3*bitLength (1799+2*N))) (hΓ : Γ≤1) :
    let p := withDefaults N T H A A0 Cv (some Cp)
    (1/power (2*squeezePower p))*(X+Γ) <
      1/(power (1200+2*compressionBits H)*((N:Rat)*N)*((T:Rat)*T*T)) := by
  intro p
  let E := 62+22*Cp+3*bitLength (1799+2*N)
  let G := 1200+2*compressionBits H+2*bitLength N+3*bitLength T
  let d := power (1200+2*compressionBits H)*((N:Rat)*N)*((T:Rat)*T*T)
  let K := 2*squeezePower p
  change (1/power K)*(X+Γ)<1/d
  have hN := Rat.natCast_pos.mpr hn
  have hT := Rat.natCast_pos.mpr ht
  have hd : 0<d := Rat.mul_pos (Rat.mul_pos (power_pos _) (Rat.mul_pos hN hN))
    (Rat.mul_pos (Rat.mul_pos hT hT) hT)
  have hden : d ≤ power G := cut_denominator_box N T (compressionBits H)
  have hnum : X+Γ ≤ power (E+1) := by
    change X≤power E at hX
    have h := power_one_le E
    rw [power_succ]
    grind
  have hbound : (X+Γ)*d ≤ power ((E+1)+G) := mul_box hnum hden (Rat.le_of_lt hd)
  have hexp : ((E+1)+G)+1≤K := by
    have h := cut_default_exponent N T H A A0 Cv Cp hcv
    change 63+22*Cp+3*bitLength (1799+2*N)+G<K at h
    unfold E
    omega
  have hpow := power_mono _ _ hexp
  rw [power_succ] at hpow
  have hpos := power_pos ((E+1)+G)
  have hsmall : (X+Γ)*d/power K<1 := (Rat.div_lt_iff (power_pos K)).mpr (by grind)
  apply (Rat.lt_div_iff hd).mpr
  calc
    1/power K*(X+Γ)*d = (X+Γ)*d/power K := by simp only [Rat.div_def,Rat.one_mul]; grind
    _ < 1 := hsmall

#print axioms scheduled_cut_error
end ConvexUnfolding.SectionJ.Development.SourceCut
