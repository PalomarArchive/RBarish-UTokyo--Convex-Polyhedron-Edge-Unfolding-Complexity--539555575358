module
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegral
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Binding integral height coefficients and plane codes to the original tables
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.HingeIntegral
open Lean.Grind Std ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionK.ExteriorAtlas
open ConvexUnfolding.SectionK.ExteriorGrid
set_option maxRecDepth 12000
private theorem checked_slopeWord : (List.range 394).all (fun i => decide (slopeWord i=slopeCode[i]?.getD 0))=true := by decide +kernel

theorem slopeWord_eq (i : Nat) : slopeWord i=slopeCode[i]?.getD 0 := by
  by_cases h : i<394
  · exact _root_.of_decide_eq_true (List.all_eq_true.mp checked_slopeWord i (List.mem_range.mpr h))
  · have hs : slopeCode.size=394 := by decide +kernel
    have hi : slopeCode.size≤i := by omega
    simp only [slopeWord,if_neg h,Array.getElem?_eq_none hi,Option.getD_none]

private theorem checked_potentialWord : (List.range 394).all (fun i => decide (potentialWord i=potentialCode[i]?.getD 0))=true := by decide +kernel

theorem potentialWord_eq (i : Nat) : potentialWord i=potentialCode[i]?.getD 0 := by
  by_cases h : i<394
  · exact _root_.of_decide_eq_true (List.all_eq_true.mp checked_potentialWord i (List.mem_range.mpr h))
  · have hs : potentialCode.size=394 := by decide +kernel
    have hi : potentialCode.size≤i := by omega
    simp only [potentialWord,if_neg h,Array.getElem?_eq_none hi,Option.getD_none]

private theorem checked_integerCoeff : (List.range 388).all (fun i => decide ((integerCoeff i : Rat)=(scaleI : Rat)*(coefficients[i]?.getD 0)))=true := by decide +kernel

theorem integerCoeff_eq (i : Nat) : (integerCoeff i : Rat)=(scaleI : Rat)*(coefficients[i]?.getD 0) := by
  by_cases h : i<388
  · exact _root_.of_decide_eq_true (List.all_eq_true.mp checked_integerCoeff i (List.mem_range.mpr h))
  · have hs : coefficients.size=388 := by decide +kernel
    have hi : coefficients.size≤i := by omega
    simp only [integerCoeff,if_neg h,Array.getElem?_eq_none hi,Option.getD_none,Rat.intCast_zero,Rat.mul_zero]

theorem affineCodes_eq (s : Nat) :
    affineCodes s=(packed slopeCode 7 s,packed potentialCode 7 s) := by
  simp only [affineCodes,fieldCode,packed,slopeWord_eq,potentialWord_eq,FastTable.ag_array]

private theorem possible_starts : (List.range 29).all (fun i =>
    (positive i).all fun e => startCode e.1==1)=true := by decide +kernel

theorem direction_eq (s t : Nat) : direction s t=positiveIndex s t := by
  by_cases zero : startCode s=0
  · simp only [direction,if_pos zero]
    symm
    apply List.find?_eq_none.mpr
    intro k hk h
    have hmem := _root_.of_decide_eq_true h
    have one := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp possible_starts k hk) (s,t) hmem)
    change startCode s=1 at one
    omega
  · simp only [direction,if_neg zero]

theorem scalar_eq (tab : Array Nat) (i : Nat) : (scalar tab i : Rat)=(scaleI : Rat)*coeff tab i := by
  show (integerCoeff (packed tab 10 i) : Rat) = _
  rw [integerCoeff_eq]
  simp only [coeff, FastTable.ag_array]

#print axioms scalar_eq
end ConvexUnfolding.SectionK.ReliefPackets.Winding.HingeIntegral
