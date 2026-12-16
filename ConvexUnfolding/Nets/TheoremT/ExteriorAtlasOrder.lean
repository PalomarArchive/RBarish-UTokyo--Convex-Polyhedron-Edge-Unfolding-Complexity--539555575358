module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# From the modular incidence test to open-segment exclusion
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

open Lean.Grind

theorem before_trans {a b c : Zi} (hab : beforeI a b) (hbc : beforeI b c) : beforeI a c := by
  unfold beforeI at *
  omega

theorem rank_strict (hs : ∀ i, i<4004 → pointCheck i=true) {i j : Nat}
    (hij : i<j) (hj : j<4004) : beforeI (rankPoint i) (rankPoint j) := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hk := hs k (by omega)
    have hn : k+1 ≠ 4004 := by omega
    simp only [pointCheck,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,hn,false_or] at hk
    by_cases he : i=k
    · exact he ▸ hk.2
    · exact before_trans (ih (by omega) (by omega)) hk.2

theorem scaled_lex (D : Rat) (hD : 0<D) (a b : Zi) (h : beforeI a b) :
    lexPt (scaledPoint D a) (scaledPoint D b) := by
  have coord (i j : Int) (hi : i<j) : (i : Rat)/D<(j : Rat)/D := by
    have h' : (i : Rat)<(j : Rat) := by exact_mod_cast hi
    simpa only [Rat.div_def] using Rat.mul_lt_mul_of_pos_right h' (Rat.inv_pos.mpr hD)
  rcases h with h|⟨h,h'⟩
  · exact Or.inl (coord _ _ h)
  · exact Or.inr ⟨congrArg (fun z : Int => (z : Rat)/D) h,coord _ _ h'⟩

theorem lex_asymm {a b : Rat × Rat} (h : lexPt a b) : ¬lexPt b a := by
  unfold lexPt at *
  grind

theorem open_segment_excluded (D : Rat) (hD : 0<D) (hs : ∀ i, i<4004 → pointCheck i=true)
    (a b p : Nat) (ha : a<4004) (hb : b<4004) (hp : p<4004)
    (hab : a<b) (hc : segmentCheck a b=true) (t : Rat) (ht : 0<t) (ht' : t<1) :
    scaledPoint D (rankPoint p)≠betweenPt (scaledPoint D (rankPoint a)) (scaledPoint D (rankPoint b)) t := by
  let P := fun i => scaledPoint D (rankPoint i)
  have hO {i j : Nat} (hij : i<j) (hj : j<4004) : lexPt (P i) (P j) :=
    scaled_lex D hD _ _ (rank_strict hs hij hj)
  intro h
  have ⟨hap,hpb⟩ := interpolation_between (P a) (P b) (hO hab hb) t ht ht'
  change P p=betweenPt (P a) (P b) t at h
  rw [←h] at hap hpb
  have hleft : a<p := by
    by_cases he : p=a
    · rw [he] at hap
      exact False.elim (lex_asymm hap hap)
    · by_cases h' : p<a
      · exact False.elim (lex_asymm hap (hO h' ha))
      · omega
  have hright : p<b := by
    by_cases he : p=b
    · rw [he] at hpb
      exact False.elim (lex_asymm hpb hpb)
    · by_cases h' : b<p
      · exact False.elim (lex_asymm hpb (hO h' hp))
      · omega
  have hr (i : Nat) (hi : i<4004) : residues i=residue 1048573 (rankPoint i) :=
    by
      have hc := hs i hi
      simp only [pointCheck,Bool.and_eq_true,beq_iff_eq] at hc
      exact hc.1
  have hmin : min a b=a := Nat.min_eq_left (by omega)
  have hmax : max a b=b := Nat.max_eq_right (by omega)
  have hn := rank_incidence a b p hc (by rw [hmin]; exact hr a ha)
    (by rw [hmax]; exact hr b hb) (hr p hp) (by omega) (by omega)
  rw [hmin,hmax] at hn
  exact hn (interpolation_area_zero D (Rat.ne_of_gt hD) _ _ _ t h)

#print axioms open_segment_excluded
end ConvexUnfolding.SectionK.ExteriorAtlas
