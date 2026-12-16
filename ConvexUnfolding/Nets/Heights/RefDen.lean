module

public import ConvexUnfolding.Nets.Heights.Bridges
public import ConvexUnfolding.Nets.Heights.FixedDen

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# M7(b) discharged: `RefHeightDenominators 2288` (bridge from SB's `fixedDen` and REF's corners)

Module `ConvexUnfolding.Nets.Heights.RefDen`,
namespace `ConvexUnfolding.SectionI.Ext`.

Proved (no hypotheses):
* `den_dvd_of_int`: if `q·D` is an integer then `den q ∣ D`;
* **`refHeightDenominators : RefHeightDenominators 2288`**: for every valid word `x` and its
  preliminary reference `o`, one `D = SizeBounds.fixedDen (srcT x) ≤ 2^(9·bitLength T + 2288)`
  is a multiple of the denominator of `refH o v` at **every** non-source label `v` (birth labels
  included, so the statement is stronger than required).

Route: a non-source label `v < 901+N` is `sourceShift N j`; `j` is a corner of some triple of
`labels14` (REF `labels14_cover`), so `refPoint o v` is that corner of the fixed history
(REF `refPoint_corner`), whose height times `fixedDen T` is an integer (SB `fixed_heights_den`).
Labels `v ≥ 901+N` have reference point zero (REF `refPoint_outside`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionI.FixedSupportCompletion

/-- If `q·D` is an integer, the denominator of `q` divides `D`. -/
theorem den_dvd_of_int (q : Rat) (D : Nat) (n : Int) (h : q*(D:Rat)=(n:Rat)) : q.den ∣ D := by
  have h1 : (q*(D:Rat)).den=1 := by rw [h]; rfl
  rw [Rat.den_mul] at h1
  have hD1 : (D:Rat).den=1 := rfl
  have hDn : (D:Rat).num=(D:Int) := rfl
  rw [hD1,hDn,Nat.mul_one] at h1
  have hg : (q.num*(D:Int)).natAbs.gcd q.den ∣ q.den := Nat.gcd_dvd_right _ _
  have he : q.den=(q.num*(D:Int)).natAbs.gcd q.den := by
    have := Nat.div_mul_cancel hg
    rw [h1,Nat.one_mul] at this
    exact this.symm
  have hd : q.den ∣ (q.num*(D:Int)).natAbs := by
    rw [he]; exact Nat.gcd_dvd_left _ _
  rw [Int.natAbs_mul] at hd
  exact Nat.Coprime.dvd_of_dvd_mul_left q.reduced.symm hd

/-- **M7(b): `log2 D_T ≤ 9·LT + 2288`** for the preliminary reference heights, at every
non-source label (with `D = SizeBounds.fixedDen T`). -/
theorem refHeightDenominators : RefHeightDenominators 2288 := by
  intro x src hx o ho
  obtain ⟨_,hTx,_,_,_,_,_,hT0,_⟩ := Con.source_link x src hx 0 0 o ho
  have hT : 1≤srcT x := by rw [←hTx]; exact hT0
  obtain ⟨out,hrun,hh,hcor⟩ := Con.RefSem.refPoint_corner x src hx 0 0 o ho
  have hden := SizeBounds.fixed_heights_den (srcN x) (srcT x) hT o.environment hrun out hh
  refine ⟨SizeBounds.fixedDen (srcT x),SizeBounds.fixedDen_pos _ hT,SizeBounds.fixedDen_le _,?_⟩
  intro v hv _
  by_cases hlt : v<901+srcN x
  · obtain ⟨j,hj,rfl⟩ := Con.RefSem.notSrc_shift (srcN x) v hv hlt
    obtain ⟨i,t,ht,hct⟩ := Con.RefSem.labels14_cover j hj
    have hlen : out.length=labels14.length := by
      rw [actual_length o.environment hrun _ out hh,final_face_count]
    have hi : i<out.length := by
      rw [hlen]; obtain ⟨h1,_⟩ := List.getElem?_eq_some_iff.mp ht; exact h1
    have hf : out[i]?=some out[i] := List.getElem?_eq_getElem hi
    have hm := hden out[i] (List.getElem_mem hi)
    unfold refH
    rcases hct with hc|hc|hc
    · rw [hcor i out[i] t j _ hf ht (Or.inl ⟨hc,rfl⟩)]
      obtain ⟨n,hn⟩ := hm.1
      exact den_dvd_of_int _ _ n hn
    · rw [hcor i out[i] t j _ hf ht (Or.inr (Or.inl ⟨hc,rfl⟩))]
      obtain ⟨n,hn⟩ := hm.2.1
      exact den_dvd_of_int _ _ n hn
    · rw [hcor i out[i] t j _ hf ht (Or.inr (Or.inr ⟨hc,rfl⟩))]
      obtain ⟨n,hn⟩ := hm.2.2
      exact den_dvd_of_int _ _ n hn
  · unfold refH
    rw [Con.RefSem.refPoint_outside x src hx 0 0 o ho v (by omega)]
    exact Nat.one_dvd _

end ConvexUnfolding.SectionI.Ext
