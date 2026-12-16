module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseBaselineFloor
public import ConvexUnfolding.Nets.Tables.ReliefCoarseBaselineStars
public import ConvexUnfolding.Nets.Tables.ReliefCoarseChart

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Projection error from rounding the three baseline heights

The direction and the two corner records are arbitrary. Thus it suffices
to bound the normalized direction in each coordinate.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionC.CircuitBounds ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionK.ExteriorGrid

set_option maxRecDepth 12000

private theorem projected_row_box (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true)
    (hgrad : ∀ q, q<1797 → Magn (2^145) (capG P H N (layoutOf P N e) q))
    (f g : Nat) (hf : f<1797) (hg : g<1797) (r : Row) (ha : r.1<3) (hb : r.2.1<3)
    (hdir : Box r.2.2 1) : Bounded (rowValue P H nuC circumC N e f g r) (2^310) := by
  let M : Rat := 2^145
  have roots := bridge_box P H N hN e hP hd 0 M (by decide +kernel) (Nat.dvd_zero _) hgrad
  have value (q : Nat) (hq : q<1797) (a : Nat) (ha : a<3) :
      Box (nominalValue P H nuC circumC N e q a) (60000*M*M) := by
    let L := layoutOf P N e
    let p := tableCorner P N e q ⟨a,ha⟩
    let k := nominalPair P H nuC circumC N e q
    have hpt := nominal_corner_box P N e hP q hq ⟨a,ha⟩
    have hp := nominal_pair_bound P H nuC circumC N hN e hP hd 0 M hgrad roots q hq
    have hval := vector_add (vector_strain (hgrad q hq) hpt) (vector_add hp.2 (vector_scale hp.1 (vector_J hpt)))
    have hsame : nominalValue P H nuC circumC N e q a=rigidAt (capG P H N L q) k p := by
      change valueOf P H nuC circumC N e q a=_
      unfold valueOf
      rw [triList_getD_corner _ _ ha]
      rfl
    rw [hsame]
    apply box_mono _ _ _ ⟨hval.1.magnitude,hval.2.magnitude⟩
    decide +kernel
  exact bounded_mono _ _ _ (det_box _ _ _ _ hdir (box_sub _ _ _ _
    (value g hg r.2.1 hb) (value f hf r.1 ha))) (by decide +kernel)

theorem hat_projected_response (P : Nat → Q2) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (i : Fin 3)
    (f g : Nat) (hf : f<1797) (hg : g<1797) (r : Row) (ha : r.1<3) (hb : r.2.1<3)
    (hdir : Box r.2.2 1) :
    let R := fun H => rowValue P H nuC circumC N e f g r
    Bounded (R (templateLift N (rawHat i))-R (fun _ => 0)) (2^311) := by
  intro R
  have h0 (q : Nat) (_ : q<1797) : Magn (2^145) (capG P (fun _ => 0) N (layoutOf P N e) q) := by
    have hz : capG P (fun _ => 0) N (layoutOf P N e) q=(0,0) := by
      simp only [capG,gradient,lH,Rat.sub_self,Rat.mul_zero,Rat.zero_mul,Rat.div_def]
    rw [hz]
    have h := box_zero (2^145) (by decide +kernel)
    exact ⟨zeroGrid h.1,zeroGrid h.2⟩
  have hh (q : Nat) (hq : q<1797) : Magn (2^145) (capG P (templateLift N (rawHat i)) N (layoutOf P N e) q) := by
    have h := lift_cap P N e hP hd (rawHat i) (2^144) (by decide +kernel) q hq (raw_hat_slope i q hq)
    have h' := box_mono _ _ (2^145) h (by decide +kernel)
    exact ⟨zeroGrid h'.1,zeroGrid h'.2⟩
  have per H := projected_row_box P H N hN e hP hd
  exact bounded_mono _ _ _ (bounded_sub _ _ _ _ (per _ hh f g hf hg r ha hb hdir)
    (per _ h0 f g hf hg r ha hb hdir)) (by decide +kernel)

theorem floor_projection_error (P : Nat → Q2) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (T : Nat) (hT : 1≤T)
    (f g : Nat) (hf : f<1797) (hg : g<1797) (r : Row) (ha : r.1<3) (hb : r.2.1<3)
    (hdir : Box r.2.2 1) :
    let R := fun H => rowValue P H nuC circumC N e f g r
    let d := fun i => (baselineFactor i*desired i T-baselineRelief i T*baselineRelief i T)*
      (R (templateLift N (rawHat i))-R (fun _ => 0))
    Bounded (d 0+d 1+d 2) (radius 1000*(1/(T:Rat))) := by
  intro R d
  let τ := 1/(T:Rat)
  have ht : (1:Rat)≤(T:Rat) := by exact_mod_cast hT
  have hp : 0<τ := inverse_positive _ (by grind)
  have hx (i : Fin 3) : Bounded (d i) (((3/power 2048)*τ)*2^311) := by
    obtain ⟨h0,h1⟩ := baseline_square_error i T hT
    have hu : 0≤(3/power 2048)*τ := Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt hp)
    exact bounded_mul _ _ _ _ ⟨by grind,h1⟩ (hat_projected_response P N hN e hP hd i f g hf hg r ha hb hdir)
  apply bounded_mono _ _ _ (bounded_add _ _ _ _ (bounded_add _ _ _ _ (hx 0) (hx 1)) (hx 2))
  have hc : 3*((3/power 2048)*(2:Rat)^311)≤radius 1000 := by decide +kernel
  have he := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt hp)
  change _≤radius 1000*τ
  grind

#print axioms floor_projection_error
end ConvexUnfolding.SectionK.ReliefPackets
