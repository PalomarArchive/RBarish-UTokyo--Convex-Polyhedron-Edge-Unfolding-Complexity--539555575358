module
public import ConvexUnfolding.Nets.Tables.ReliefWindingNormalization
public import ConvexUnfolding.Nets.PropW.FaceAlgebra

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Uniqueness of the signed normalized contact direction
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.PropW

private theorem pos_norm (d : Q2) (t : Rat) (ht : 0<t) :
    normalization (scale2 t d)=t*normalization d := by
  have ab (x : Rat) : (t*x).abs=t*x.abs := by
    rw [Rat.mul_comm t x,abs_mul_nonneg_right _ _ (Rat.le_of_lt ht),Rat.mul_comm]
  have mx (x y : Rat) : max (t*x) (t*y)=t*max x y := by
    have he : t*x≤t*y ↔ x≤y :=
      ⟨fun h => Rat.le_of_mul_le_mul_left h ht,fun h => Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt ht)⟩
    simp only [Rat.max_def,he]
    split <;> rfl
  have hz : t*d.1=0 ↔ d.1=0 := by
    constructor
    · intro h
      have := Rat.mul_inv_cancel t (Rat.ne_of_gt ht)
      have eq := congrArg (fun x : Rat => x*t⁻¹) h
      grind
    · intro h; rw [h,Rat.mul_zero]
  have hle : t*d.2≤0 ↔ d.2≤0 := by
    have ne := Rat.mul_pos_iff_of_pos_left (b:=d.2) ht
    grind
  simp only [normalization,scale2,ab,mx,Rat.mul_neg_iff_of_pos_left ht,hz,hle]
  split <;> grind

private theorem neg_norm (d : Q2) : normalization (scale2 (-1) d)= -normalization d := by
  have eq (x : Rat) : (-1)*x= -x := by grind
  simp only [normalization,scale2,eq,Rat.abs_neg]
  by_cases zero : d=(0,0)
  · subst d; decide +kernel
  have hv : d.1≠0 ∨ d.2≠0 := by
    apply Classical.byContradiction; intro h
    exact zero (Prod.ext (by grind) (by grind))
  split <;> split <;> grind

theorem normalization_scale (d : Q2) (t : Rat) (ht : t≠0) :
    normalization (scale2 t d)=t*normalization d := by
  by_cases pos : 0<t
  · exact pos_norm d t pos
  have eq : scale2 t d=scale2 (-1) (scale2 (-t) d) := by apply Prod.ext <;> dsimp only [scale2] <;> grind
  rw [eq,neg_norm,pos_norm _ _ (by grind)]; grind

theorem normalized_scale (d : Q2) (t : Rat) (ht : t≠0) : normalized (scale2 t d)=normalized d := by
  unfold normalized
  rw [normalization_scale d t ht]
  have inv := Rat.mul_inv_cancel t ht
  apply Prod.ext <;> simp only [scale2,Rat.div_def,Rat.one_mul,Rat.inv_mul_rev] <;> grind

theorem normalized_idempotent (d : Q2) : normalized (normalized d)=normalized d := by
  by_cases hz : normalization d=0
  · have zero : normalized d=(0,0) := by
      rw [normalized,hz,show (1:Rat)/0=0 by decide +kernel]
      simp only [scale2,Rat.zero_mul]
    rw [zero]; decide +kernel
  · have nt : 1/normalization d≠0 := by
      intro eq
      have h := Rat.div_mul_cancel (a:=1) hz
      rw [eq,Rat.zero_mul] at h; contradiction
    exact normalized_scale d (1/normalization d) nt

theorem normalized_case_axis (d u : Q2) (z : Rat) (hz : z≠0) (he : scale2 z d=normalized u) :
    normalized u=normalized d := by
  rw [←normalized_idempotent u,←he,normalized_scale d z hz]

#print axioms normalized_case_axis
end ConvexUnfolding.SectionK.ReliefPackets.Winding
