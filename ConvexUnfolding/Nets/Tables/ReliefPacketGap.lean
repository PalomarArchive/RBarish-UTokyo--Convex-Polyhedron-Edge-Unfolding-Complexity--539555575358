module
public import ConvexUnfolding.Nets.Heights.Quadratic

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The selector gap at any emitted row with a nonzero evaluation

The zero branch is exactly a zero diagonal polynomial. This separates the
remaining geometry of rejected zero rows from all strict certificate rows.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)
open ConvexUnfolding.SectionB.FiniteSchedule (rowGapExponent)
open ConvexUnfolding.SectionC.DyadicBounds (radius radius_pos)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

theorem coeff_witness_at {row : DiagRow} {m : Nat} {R : Nat → Rat}
    (h : diagValue row m R≠0) : row.constant≠0 ∨ ∃ a, a∈row.coefficients ∧ a≠0 := by
  apply Classical.byContradiction
  intro hh
  have hc : row.constant=0 := by
    apply Classical.byContradiction
    exact fun hn => hh (Or.inl hn)
  apply h
  unfold diagValue
  rw [hc,Rat.zero_add]
  apply psum_zero'
  intro k _
  have ha : coeffAt row k=0 := by
    unfold coeffAt
    cases hk : row.coefficients[k]? with
    | none => simp only [List.getD_eq_getElem?_getD,hk,Option.getD_none]
    | some a =>
      simp only [List.getD_eq_getElem?_getD,hk,Option.getD_some]
      apply Classical.byContradiction
      exact fun hn => hh (Or.inr ⟨a,List.mem_of_getElem? hk,hn⟩)
  rw [ha,Rat.zero_mul,Rat.zero_mul]

theorem selected_gap_at_coeff (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (hS : StateRowBound x) (hD : DiagonalForm x)
    (o o' : Output) (ho : Con.preliminary x=some o) (ho' : Con.reference coeffHeight x=some o')
    (e : W) (he : e.length=2697) (hd : decode (srcN x) e=true) (hel : Eligible (refP o) (srcN x) e)
    (f g : Nat) (r : Row) (hr : IsRow (refP o) (srcN x) e f g r)
    (hc : let t := compileRow (refP o) (refH o) nuC circumC (srcN x) e f g r
          t.constant≠0 ∨ ∃ a, a∈t.coefficients ∧ a≠0) :
    radius (rowGapExponent (coeffHeight x))≤rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r ∨
      rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r≤-radius (rowGapExponent (coeffHeight x)) := by
  rw [((twoPasses coeffHeight x) o o' ho ho' e he hd).2 f g r hr,hD o ho e he hd hel f g r hr]
  have hmem := isRow_mem_stateRows (refP o) (refH o) nuC circumC (srcN x) e hel f g r hr
  have hT : 1≤srcT x := by
    rw [Interface.srcT_of_parse hx]
    exact ReliefSelection.sourceT_pos src hx
  apply row_gap_at _ _ _ _ _ (Nat.le_refl _)
  · intro q hq
    exact height_mono (expanded_height_closed _ _ _ (hS o ho e he hd) _ hmem q hq) (closedHeight_le_coeffHeight hx)
  · apply nonzero_expansion _ _ _ (scale_ne_zero _ _ hT)
    · rw [compileRow_length,baseReliefs_length]
    · exact hc

theorem selected_gap_at_value (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (hS : StateRowBound x) (hD : DiagonalForm x)
    (o o' : Output) (ho : Con.preliminary x=some o) (ho' : Con.reference coeffHeight x=some o')
    (e : W) (he : e.length=2697) (hd : decode (srcN x) e=true) (hel : Eligible (refP o) (srcN x) e)
    (f g : Nat) (r : Row) (hr : IsRow (refP o) (srcN x) e f g r)
    (hne : rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r≠0) :
    radius (rowGapExponent (coeffHeight x))≤rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r ∨
      rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r≤-radius (rowGapExponent (coeffHeight x)) := by
  apply selected_gap_at_coeff x src hx hS hD o o' ho ho' e he hd hel f g r hr
  rw [((twoPasses coeffHeight x) o o' ho ho' e he hd).2 f g r hr,hD o ho e he hd hel f g r hr] at hne
  exact coeff_witness_at hne

theorem zero_forces_coeff_zero (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (hS : StateRowBound x) (hD : DiagonalForm x)
    (o o' : Output) (ho : Con.preliminary x=some o) (ho' : Con.reference coeffHeight x=some o')
    (e : W) (he : e.length=2697) (hd : decode (srcN x) e=true) (hel : Eligible (refP o) (srcN x) e)
    (f g : Nat) (r : Row) (hr : IsRow (refP o) (srcN x) e f g r)
    (hz : rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r=0) :
    let t := compileRow (refP o) (refH o) nuC circumC (srcN x) e f g r
    t.constant=0 ∧ ∀ a, a∈t.coefficients → a=0 := by
  have hpos := radius_pos (rowGapExponent (coeffHeight x))
  have hn := selected_gap_at_coeff x src hx hS hD o o' ho ho' e he hd hel f g r hr
  rw [hz] at hn
  constructor
  · apply Classical.byContradiction
    intro hc
    rcases hn (Or.inl hc) with h|h <;> grind
  · intro a ha
    apply Classical.byContradiction
    intro hne
    rcases hn (Or.inr ⟨a,ha,hne⟩) with h|h <;> grind

#print axioms selected_gap_at_value
#print axioms zero_forces_coeff_zero
end ConvexUnfolding.SectionK.ReliefPackets
