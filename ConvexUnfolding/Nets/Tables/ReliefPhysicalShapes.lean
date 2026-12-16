module
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalShape00
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalShape01
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalShape02
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalShape03
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalShape04
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalShape05
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalAffineSound
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All projected physical models and their slot checks
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
theorem physical_shapes_valid (i : Nat) (hi : i<170) : validAffine i=true := by
  by_cases h32 : i<32
  · exact physical_shapes_0 i (by omega) h32
  by_cases h64 : i<64
  · exact physical_shapes_32 i (by omega) h64
  by_cases h96 : i<96
  · exact physical_shapes_64 i (by omega) h96
  by_cases h128 : i<128
  · exact physical_shapes_96 i (by omega) h128
  by_cases h160 : i<160
  · exact physical_shapes_128 i (by omega) h160
  exact physical_shapes_160 i (by omega) hi

theorem physical_face_range (a n : Nat) (h : (List.range' a n).all fastRepFace=true) :
    (List.range' a n).all repFaceCheck=true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact fastFace_sound physical_shapes_valid i (List.all_eq_true.mp h i hi)

theorem physical_turn_range (a n : Nat) (h : (List.range' a n).all fastTurn=true) :
    (List.range' a n).all checkTurn=true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact fastTurn_sound physical_shapes_valid i (List.all_eq_true.mp h i hi)

#print axioms physical_face_range
#print axioms physical_turn_range
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
