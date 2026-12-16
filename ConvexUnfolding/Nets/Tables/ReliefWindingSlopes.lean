module
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw0
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw1
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw2
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw3
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw4
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw5
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw6
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw7
public import ConvexUnfolding.Nets.Tables.ReliefWindingClass0
public import ConvexUnfolding.Nets.Tables.ReliefWindingClass1
public import ConvexUnfolding.Nets.Tables.ReliefWindingClass2
public import ConvexUnfolding.Nets.Tables.ReliefWindingClass3
public import ConvexUnfolding.Nets.Tables.ReliefWindingClass4
public import ConvexUnfolding.Nets.Tables.ReliefWindingClass5
public import ConvexUnfolding.Nets.Tables.ReliefWindingClass6
public import ConvexUnfolding.Nets.Tables.ReliefWindingRot0
public import ConvexUnfolding.Nets.Tables.ReliefWindingRot1
public import ConvexUnfolding.Nets.Tables.ReliefWindingRot2
public import ConvexUnfolding.Nets.Tables.ReliefWindingRot3
public import ConvexUnfolding.Nets.Tables.ReliefWindingRot4
public import ConvexUnfolding.Nets.Tables.ReliefWindingRot5
public import ConvexUnfolding.Nets.Tables.ReliefWindingRot6
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegerSound

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw and placed slopes of all decoded exterior faces
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

theorem rotations_checked : (List.range (rawClasses*7)).all rotatedCheck=true := by
  rw [List.range_eq_range']
  exact (checked_append 0 87 116
    (checked_append 0 29 58
      rotationSheet0
      (checked_append 29 29 29 rotationSheet1 rotationSheet2))
    (checked_append 87 58 58
      (checked_append 87 29 29 rotationSheet3 rotationSheet4)
      (checked_append 145 29 29 rotationSheet5 rotationSheet6)))

theorem raw_bind (q b : Nat) (hq : q<1797) (hb : b<4) :
    gradient rawPoint (basicHeight b) (F0 q)=rawSlope (rawClass q) b := by
  have h : (List.range' 0 1797).all rawCheck=true :=
    (checked_append 0 900 897
    (checked_append 0 450 450
      (checked_append 0 225 225 rawSheetPart0 rawSheetPart1)
      (checked_append 450 225 225 rawSheetPart2 rawSheetPart3))
    (checked_append 900 450 447
      (checked_append 900 225 225 rawSheetPart4 rawSheetPart5)
      (checked_append 1350 225 222 rawSheetPart6 rawSheetPart7)))
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h q
    (List.mem_range'_1.mpr ⟨Nat.zero_le _,hq⟩)) b (List.mem_range.mpr hb))

theorem slope_bind (j f b : Nat) (hj : j<7) (hf : f<1797) (hb : b<4) (hh : matchesSheet j f=true) :
    slope j f b=estimated j f b := by
  have chunk : (List.range' (1797*j) 1797).all classCheck=true := by
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact classes0
    · exact classes1
    · exact classes2
    · exact classes3
    · exact classes4
    · exact classes5
    · exact classes6

  have h := List.all_eq_true.mp chunk (1797*j+f) (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  simp only [classCheck,show (1797*j+f)/1797=j by omega,show (1797*j+f)%1797=f by omega,
    hh,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h
  have hn : rawClasses=29 := rfl
  have hu := List.all_eq_true.mp rotations_checked (j*rawClasses+rawClass f)
    (List.mem_range.mpr (by rw [hn] at h ⊢; omega))
  have hdiv : (j*rawClasses+rawClass f)/rawClasses=j := by rw [hn] at h ⊢; omega
  have hmod : (j*rawClasses+rawClass f)%rawClasses=rawClass f := by rw [hn] at h ⊢; omega
  simp only [rotatedCheck,hdiv,hmod,Bool.or_eq_true,beq_iff_eq] at hu
  have hc := of_decide_eq_true (List.all_eq_true.mp (hu.resolve_left h.2.1) b (List.mem_range.mpr hb))
  simp only [slope,h.2.2,estimated,raw_bind f b hf hb]
  exact hc

#print axioms slope_bind
end ConvexUnfolding.SectionK.ReliefPackets.Winding
