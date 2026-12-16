module
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalAffine
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Coefficients of the projected physical fields
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem checks64 : (List.range' 64 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks68 : (List.range' 68 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks72 : (List.range' 72 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks76 : (List.range' 76 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks80 : (List.range' 80 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks84 : (List.range' 84 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks88 : (List.range' 88 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks92 : (List.range' 92 4).all validAffine=true := by decide +kernel
theorem physical_shapes_64 (i : Nat) (lo : 64≤i) (hi : i<96) : validAffine i=true := by
  have allShapes : (List.range' 64 32).all validAffine=true :=
    (checked_append 64 16 16 (checked_append 64 8 8 (checked_append 64 4 4 checks64 checks68) (checked_append 72 4 4 checks72 checks76)) (checked_append 80 8 8 (checked_append 80 4 4 checks80 checks84) (checked_append 88 4 4 checks88 checks92)))
  exact List.all_eq_true.mp allShapes i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
