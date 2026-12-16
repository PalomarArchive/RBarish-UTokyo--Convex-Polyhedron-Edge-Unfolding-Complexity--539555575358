module
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalAffine
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Coefficients of the projected physical fields
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem checks96 : (List.range' 96 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks100 : (List.range' 100 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks104 : (List.range' 104 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks108 : (List.range' 108 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks112 : (List.range' 112 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks116 : (List.range' 116 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks120 : (List.range' 120 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks124 : (List.range' 124 4).all validAffine=true := by decide +kernel
theorem physical_shapes_96 (i : Nat) (lo : 96≤i) (hi : i<128) : validAffine i=true := by
  have allShapes : (List.range' 96 32).all validAffine=true :=
    (checked_append 96 16 16 (checked_append 96 8 8 (checked_append 96 4 4 checks96 checks100) (checked_append 104 4 4 checks104 checks108)) (checked_append 112 8 8 (checked_append 112 4 4 checks112 checks116) (checked_append 120 4 4 checks120 checks124)))
  exact List.all_eq_true.mp allShapes i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
