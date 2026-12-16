module
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalAffine
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Coefficients of the projected physical fields
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem checks128 : (List.range' 128 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks132 : (List.range' 132 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks136 : (List.range' 136 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks140 : (List.range' 140 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks144 : (List.range' 144 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks148 : (List.range' 148 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks152 : (List.range' 152 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks156 : (List.range' 156 4).all validAffine=true := by decide +kernel
theorem physical_shapes_128 (i : Nat) (lo : 128≤i) (hi : i<160) : validAffine i=true := by
  have allShapes : (List.range' 128 32).all validAffine=true :=
    (checked_append 128 16 16 (checked_append 128 8 8 (checked_append 128 4 4 checks128 checks132) (checked_append 136 4 4 checks136 checks140)) (checked_append 144 8 8 (checked_append 144 4 4 checks144 checks148) (checked_append 152 4 4 checks152 checks156)))
  exact List.all_eq_true.mp allShapes i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
