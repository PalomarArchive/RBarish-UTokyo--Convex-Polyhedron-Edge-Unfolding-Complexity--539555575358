module
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagSound
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Binding the stored face tags to the physical winding slots
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem tags3584 : (List.range' 3584 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3616 : (List.range' 3616 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3648 : (List.range' 3648 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3680 : (List.range' 3680 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3712 : (List.range' 3712 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3744 : (List.range' 3744 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3776 : (List.range' 3776 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3808 : (List.range' 3808 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3840 : (List.range' 3840 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3872 : (List.range' 3872 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3904 : (List.range' 3904 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3936 : (List.range' 3936 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3968 : (List.range' 3968 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4000 : (List.range' 4000 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4032 : (List.range' 4032 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4064 : (List.range' 4064 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4096 : (List.range' 4096 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4128 : (List.range' 4128 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4160 : (List.range' 4160 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4192 : (List.range' 4192 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4224 : (List.range' 4224 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4256 : (List.range' 4256 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4288 : (List.range' 4288 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4320 : (List.range' 4320 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4352 : (List.range' 4352 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4384 : (List.range' 4384 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4416 : (List.range' 4416 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4448 : (List.range' 4448 32).all faceTagValid=true := by decide +kernel
theorem slotTags3584 (i : Nat) (lo : 3584≤i) (hi : i<4480) : faceTagValid i=true := by
  have h : (List.range' 3584 896).all faceTagValid=true :=
    (checked_append 3584 448 448 (checked_append 3584 224 224 (checked_append 3584 96 128 (checked_append 3584 32 64 tags3584 (checked_append 3616 32 32 tags3616 tags3648)) (checked_append 3680 64 64 (checked_append 3680 32 32 tags3680 tags3712) (checked_append 3744 32 32 tags3744 tags3776))) (checked_append 3808 96 128 (checked_append 3808 32 64 tags3808 (checked_append 3840 32 32 tags3840 tags3872)) (checked_append 3904 64 64 (checked_append 3904 32 32 tags3904 tags3936) (checked_append 3968 32 32 tags3968 tags4000)))) (checked_append 4032 224 224 (checked_append 4032 96 128 (checked_append 4032 32 64 tags4032 (checked_append 4064 32 32 tags4064 tags4096)) (checked_append 4128 64 64 (checked_append 4128 32 32 tags4128 tags4160) (checked_append 4192 32 32 tags4192 tags4224))) (checked_append 4256 96 128 (checked_append 4256 32 64 tags4256 (checked_append 4288 32 32 tags4288 tags4320)) (checked_append 4352 64 64 (checked_append 4352 32 32 tags4352 tags4384) (checked_append 4416 32 32 tags4416 tags4448)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
