module
public import ConvexUnfolding.Nets.Tables.RootMassMagnitude
public import ConvexUnfolding.Nets.Unfoldings.SourceCutThreshold
public import ConvexUnfolding.Polyhedron.Source.SourcePlacementInputs

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The root-cut interpolation scale in the constructor's existing squeeze
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootMass
open Lean.Grind Std
open ConvexUnfolding.SectionB.FiniteSchedule
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ.TheoremT

def cutExponent (C N T : Nat) := 620+massExponent C N+bitLength T

theorem cut_exponent_paid (N T H A A0 Cv Cp : Nat) (hcp : Cp≤Cv) :
    (62+22*Cp+3*bitLength (1799+2*N)+1)+(cutExponent Cv N T+150)+1 ≤
      2*squeezePower (withDefaults N T H A A0 Cv (some Cp)) := by
  let p := withDefaults N T H A A0 Cv (some Cp)
  have href := (HSchedule.rows p (show p.marginLossBits=2 from rfl)).2.2.2.2
  change 65550+917+4*bitLength N+2*bitLength T+8*compressionBits H+2≤squeezePower p at href
  have hg := every_requirement p (guardRequirement p) (by simp [requirements])
  change guardRequirement (withDefaults N T H A A0 Cv (some Cp))≤squeezePower p at hg
  rw [default_guardRequirement] at hg
  have hn := HSchedule.lf_le N
  change _≤2*squeezePower p
  unfold cutExponent massExponent
  omega

theorem radius_add_root (a b : Nat) : radius (a+b)=radius a*radius b := by
  have hab := radius_power (a+b)
  rw [power_add] at hab
  have ha := power_radius a
  have hb := power_radius b
  calc
    radius (a+b) = (radius (a+b)*(power a*power b))*(radius a*radius b) := by grind
    _ = _ := by rw [hab,Rat.one_mul]

theorem cut_interpolation (C N T : Nat) (hT : 0<T) :
    let F := power (massExponent C N)
    let lam := radius (cutExponent C N T)
    1≤F ∧ 0<lam ∧ lam<1/2 ∧
      lam*(1536*F) ≤ SectionC.SourcePlacementInputs.nu/(T:Rat)/64 := by
  intro F lam
  have hl : lam≤radius 2 := radius_mono _ _ (by unfold cutExponent; omega)
  refine ⟨power_one_le _,radius_pos _,by change lam≤1/4 at hl; grind,?_⟩
  let L := bitLength T
  have hcancel := radius_power (massExponent C N)
  have he : lam = radius 620 * radius (massExponent C N) * radius L := by
    unfold lam cutExponent
    rw [radius_add_root (620+_) _,radius_add_root 620]
  have hsmall : radius 620*1536 ≤ SectionC.SourcePlacementInputs.nu/64 := by decide +kernel
  have ht := natCast_le_power T L (HSchedule.lt_two_pow_bitLength _)
  have hpos := Rat.natCast_pos.mpr hT
  have htinv := (SectionC.CircuitBounds.positive_inverse_bound (power L) (T:Rat) hpos ht).2
  change radius L ≤ 1/(T:Rat) at htinv
  have h1 := Rat.mul_le_mul_of_nonneg_right hsmall (Rat.le_of_lt (radius_pos L))
  have h2 := Rat.mul_le_mul_of_nonneg_left htinv
    (show 0≤SectionC.SourcePlacementInputs.nu/64 by decide +kernel)
  rw [he]
  change radius 620*radius (massExponent C N)*radius L*(1536*power (massExponent C N))≤_
  have eq : radius 620*radius (massExponent C N)*radius L*(1536*power (massExponent C N))=
      radius 620*1536*radius L := by grind
  rw [eq]
  apply Rat.le_trans h1
  simp only [Rat.div_def,Rat.one_mul] at h2 ⊢
  grind

theorem scheduled_root_error (N T H A A0 Cv Cp : Nat) (hcp : Cp≤Cv) (X Γ : Rat)
    (hX : X≤power (62+22*Cp+3*bitLength (1799+2*N))) (hΓ : Γ≤1) :
    let p := withDefaults N T H A A0 Cv (some Cp)
    radius (2*squeezePower p)*(X+Γ)<radius (cutExponent Cv N T)*radius 150 := by
  intro p
  let E := 62+22*Cp+3*bitLength (1799+2*N)
  let D := cutExponent Cv N T+150
  let K := 2*squeezePower p
  have hN : X+Γ≤power (E+1) := by
    change X≤power E at hX
    have h := power_one_le E
    rw [power_succ]
    grind
  have hpaid := cut_exponent_paid N T H A A0 Cv Cp hcp
  have hs := power_mono ((E+1)+D+1) K hpaid
  rw [power_succ] at hs
  have hprod := Rat.mul_le_mul_of_nonneg_right hN (power_nonneg D)
  rw [←power_add] at hprod
  have hlt : (X+Γ)*power D < power K := by
    have hp := power_pos ((E+1)+D)
    grind
  have he := radius_power K
  have hd := power_radius D
  rw [←radius_add_root]
  change radius K*(X+Γ)<radius D
  have h := Rat.mul_lt_mul_of_pos_left hlt (radius_pos K)
  have h' := Rat.mul_lt_mul_of_pos_right h (radius_pos D)
  calc
    radius K*(X+Γ) = (radius K*((X+Γ)*power D))*radius D := by grind
    _ < _ := h'
    _ = _ := by rw [he,Rat.one_mul]

theorem root_side_reserve (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (D : Nat)
    (hD : D<2^bitLength (1799+2*srcN x)) :
    let R := 16*power (bitLength (1799+2*srcN x))
    CT.C5 H x o 4 R D < radius (cutExponent (Con.Cv o) (srcN x) (srcT x))*radius 150 := by
  intro R
  let p := schedP H x o
  obtain ⟨_,htarget,hsize,_,hN,_,_,hT,_⟩ := Con.source_link x src hx (compressionBits (H x))
    (1/power (reliefExponent (H x))) o href
  rw [hsize] at hN
  rw [htarget] at hT
  have hX := xco4_le7 o 4 R D (bitLength (1799+2*srcN x)) (by decide) (by decide)
    (Rat.mul_nonneg (by decide) (power_nonneg _)) Rat.le_refl (depth_power _ _ hD)
  have hG : CT.G H x o≤1 := gammaFHT_le_one (gammaExponent p) _ _ (by change 0<srcN x; omega)
    (by change 0<srcT x; omega)
  have he : tSched H x=radius (2*squeezePower p) := by
    rw [show tSched H x=1/power (2*(Con.schedule H x).k) from PropW.squeeze_sq _,Con.schedule_k H x o href] <;> rfl
  unfold CT.C5
  rw [he]
  exact scheduled_root_error _ _ _ _ _ _ _ (Con.Cp_le_Cv o) _ _ hX hG

#print axioms root_side_reserve
end ConvexUnfolding.SectionK.RootMass
