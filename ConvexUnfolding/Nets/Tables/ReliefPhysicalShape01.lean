module
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalAffine
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Coefficients of the projected physical fields
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem checks32 : (List.range' 32 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks36 : (List.range' 36 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks40 : (List.range' 40 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks44 : (List.range' 44 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks48 : (List.range' 48 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks52 : (List.range' 52 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks56 : (List.range' 56 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks60 : (List.range' 60 4).all validAffine=true := by decide +kernel
theorem physical_shapes_32 (i : Nat) (lo : 32≤i) (hi : i<64) : validAffine i=true := by
  have allShapes : (List.range' 32 32).all validAffine=true :=
    (checked_append 32 16 16 (checked_append 32 8 8 (checked_append 32 4 4 checks32 checks36) (checked_append 40 4 4 checks40 checks44)) (checked_append 48 8 8 (checked_append 48 4 4 checks48 checks52) (checked_append 56 4 4 checks56 checks60)))
  exact List.all_eq_true.mp allShapes i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
