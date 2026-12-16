module

public import ConvexUnfolding.Nets.Fibers.FwdUb
public import ConvexUnfolding.Nets.Strong.ClosedContact

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Strict closed separation from the forward row certificate

The U(b) certificate requires every corner of the second face to have a
strict finite-height comparison. Consequently the same rows separate the
closed triangles as well.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.StrictRows

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.H2W
open ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionI.Strong.ClosedContact (ContactGlued)

private theorem weighted_strict {a b c A B C : Rat}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hs : a+b+c=1)
    (hA : 0<A) (hB : 0<B) (hC : 0<C) : 0 < a*A+b*B+c*C := by
  have := Rat.mul_nonneg ha (Rat.le_of_lt hA)
  have := Rat.mul_nonneg hb (Rat.le_of_lt hB)
  have := Rat.mul_nonneg hc (Rat.le_of_lt hC)
  rcases (show 0<a ∨ 0<b ∨ 0<c by grind) with h|h|h
  · have := Rat.mul_pos h hA; grind
  · have := Rat.mul_pos h hB; grind
  · have := Rat.mul_pos h hC; grind

private theorem weighted_nonpos {a b c A B C : Rat}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hA : A≤0) (hB : B≤0) (hC : C≤0) : a*A+b*B+c*C ≤ 0 := by
  have := Rat.mul_nonneg ha (show 0≤ -A by grind)
  have := Rat.mul_nonneg hb (show 0≤ -B by grind)
  have := Rat.mul_nonneg hc (show 0≤ -C by grind)
  grind

/-- A forward certificate in either direction rules out even boundary contact. -/
theorem certAny_closedDisjoint (F : Nat) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Adm : Wt → Prop) (C Γ : Rat)
    (hT : CorTF F X Lay V Adm C Γ) (f g : Nat) (hf : f<F) (hg : g<F)
    (hAU : ∀ w ∈ U3, Adm w) (ds dr : Rat) (hC : C < ds) (hΓ : Γ < dr)
    (hX : Counterclockwise (X f)) (hL : Counterclockwise (Lay f))
    (hcert : FwdB.CertAny Lay V Adm f g ds dr) :
    ∀ p, Closed (X f) p → Closed (X g) p → False := by
  obtain ⟨wa, wb, s, ha, hb, haa, hab, hsign, hc⟩ := hcert
  let A := carry (X f) wa
  let B := carry (X f) wb
  have hg' (w : Wt) (hw : w ∈ U3) : 0 < s*orient A B (carry (X g) w) := by
    simpa only [dval_orient] using
      compOK_transfer F X Lay V Adm C Γ hT f g hf hg wa wb w haa hab (hAU w hw)
        s ds dr hsign hC hΓ (hc.1 w hw)
  have hf' (w : Wt) (hw : w ∈ U3) : s*orient A B (carry (X f) w) ≤ 0 := by
    change s*orient (carry (X f) wa) (carry (X f) wb) (carry (X f) w) ≤ 0
    rw [← dval_orient, dval_self X f wa wb w ha hb (bary_U3 w hw)]
    have e := hc.2 w hw
    rw [dval_self Lay f wa wb w ha hb (bary_U3 w hw)] at e
    unfold Counterclockwise at hX hL
    have hcoef : s*bdet wa wb w ≤ 0 := by
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_pos (show 0 < s*bdet wa wb w by grind) hL
      grind
    have := Rat.mul_nonneg (show 0≤ -(s*bdet wa wb w) by grind) (Rat.le_of_lt hX)
    grind
  have m0 : e0 ∈ U3 := List.mem_cons_self
  have m1 : e1 ∈ U3 := List.mem_cons_of_mem _ List.mem_cons_self
  have m2 : e2 ∈ U3 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  intro p hp hq
  obtain ⟨α, β, γ, hα, hβ, hγ, hz, hp⟩ := hp
  obtain ⟨a, b, c, h₁, h₂, h₃, hs, hq⟩ := hq
  have lo := weighted_nonpos hα hβ hγ (hf' e0 m0) (hf' e1 m1) (hf' e2 m2)
  have hi := weighted_strict h₁ h₂ h₃ hs (hg' e0 m0) (hg' e1 m1) (hg' e2 m2)
  simp only [carry_e0, carry_e1, carry_e2] at lo hi
  have ex := orient_combination A B (X f) α β γ hz
  have ey := orient_combination A B (X g) a b c hs
  rw [← hp] at ex
  rw [← hq] at ey
  have es : s*orient A B p ≤ 0 := by rw [ex]; grind
  have et : 0 < s*orient A B p := by rw [ey]; grind
  exact (Rat.not_lt.mpr es) et

/-- Strong pair conclusion with the original ordering and glue mask even
when the directed certificate was issued by the second face. -/
theorem certEither_contact (F : Nat) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Adm : Wt → Prop) (C Γ : Rat)
    (hT : CorTF F X Lay V Adm C Γ) (f g : Nat) (hf : f<F) (hg : g<F)
    (hAU : ∀ w ∈ U3, Adm w) (ds dr : Rat) (hC : C < ds) (hΓ : Γ < dr)
    (hXf : Counterclockwise (X f)) (hLf : Counterclockwise (Lay f))
    (hXg : Counterclockwise (X g)) (hLg : Counterclockwise (Lay g))
    (hcert : FwdB.CertAny Lay V Adm f g ds dr ∨ FwdB.CertAny Lay V Adm g f ds dr)
    (mask : Fin 3 → Bool) : ContactGlued (X f) (X g) mask := by
  intro p hp hq
  exfalso
  rcases hcert with h|h
  · exact certAny_closedDisjoint F X Lay V Adm C Γ hT f g hf hg hAU ds dr hC hΓ
      hXf hLf h p hp hq
  · exact certAny_closedDisjoint F X Lay V Adm C Γ hT g f hg hf hAU ds dr hC hΓ
      hXg hLg h p hq hp

end ConvexUnfolding.SectionJ.StrictRows

#print axioms ConvexUnfolding.SectionJ.StrictRows.certEither_contact
