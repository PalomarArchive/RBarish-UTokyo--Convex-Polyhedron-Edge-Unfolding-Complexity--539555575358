module
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalAffine
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Coefficients of the projected physical fields
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem checks0 : (List.range' 0 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks4 : (List.range' 4 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks8 : (List.range' 8 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks12 : (List.range' 12 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks16 : (List.range' 16 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks20 : (List.range' 20 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks24 : (List.range' 24 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks28 : (List.range' 28 4).all validAffine=true := by decide +kernel
theorem physical_shapes_0 (i : Nat) (lo : 0≤i) (hi : i<32) : validAffine i=true := by
  have allShapes : (List.range' 0 32).all validAffine=true :=
    (checked_append 0 16 16 (checked_append 0 8 8 (checked_append 0 4 4 checks0 checks4) (checked_append 8 4 4 checks8 checks12)) (checked_append 16 8 8 (checked_append 16 4 4 checks16 checks20) (checked_append 24 4 4 checks24 checks28)))
  exact List.all_eq_true.mp allShapes i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
