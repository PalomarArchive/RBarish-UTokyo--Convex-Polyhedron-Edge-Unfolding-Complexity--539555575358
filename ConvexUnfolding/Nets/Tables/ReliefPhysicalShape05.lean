module
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalAffine
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Coefficients of the projected physical fields
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem checks160 : (List.range' 160 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks164 : (List.range' 164 4).all validAffine=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem checks168 : (List.range' 168 2).all validAffine=true := by decide +kernel
theorem physical_shapes_160 (i : Nat) (lo : 160≤i) (hi : i<170) : validAffine i=true := by
  have allShapes : (List.range' 160 10).all validAffine=true :=
    (checked_append 160 4 6 checks160 (checked_append 164 4 2 checks164 checks168))
  exact List.all_eq_true.mp allShapes i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
