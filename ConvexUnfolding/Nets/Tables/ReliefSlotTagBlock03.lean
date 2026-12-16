module
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagSound
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Binding the stored face tags to the physical winding slots
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem tags2688 : (List.range' 2688 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2720 : (List.range' 2720 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2752 : (List.range' 2752 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2784 : (List.range' 2784 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2816 : (List.range' 2816 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2848 : (List.range' 2848 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2880 : (List.range' 2880 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2912 : (List.range' 2912 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2944 : (List.range' 2944 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2976 : (List.range' 2976 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3008 : (List.range' 3008 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3040 : (List.range' 3040 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3072 : (List.range' 3072 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3104 : (List.range' 3104 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3136 : (List.range' 3136 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3168 : (List.range' 3168 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3200 : (List.range' 3200 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3232 : (List.range' 3232 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3264 : (List.range' 3264 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3296 : (List.range' 3296 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3328 : (List.range' 3328 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3360 : (List.range' 3360 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3392 : (List.range' 3392 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3424 : (List.range' 3424 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3456 : (List.range' 3456 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3488 : (List.range' 3488 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3520 : (List.range' 3520 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags3552 : (List.range' 3552 32).all faceTagValid=true := by decide +kernel
theorem slotTags2688 (i : Nat) (lo : 2688≤i) (hi : i<3584) : faceTagValid i=true := by
  have h : (List.range' 2688 896).all faceTagValid=true :=
    (checked_append 2688 448 448 (checked_append 2688 224 224 (checked_append 2688 96 128 (checked_append 2688 32 64 tags2688 (checked_append 2720 32 32 tags2720 tags2752)) (checked_append 2784 64 64 (checked_append 2784 32 32 tags2784 tags2816) (checked_append 2848 32 32 tags2848 tags2880))) (checked_append 2912 96 128 (checked_append 2912 32 64 tags2912 (checked_append 2944 32 32 tags2944 tags2976)) (checked_append 3008 64 64 (checked_append 3008 32 32 tags3008 tags3040) (checked_append 3072 32 32 tags3072 tags3104)))) (checked_append 3136 224 224 (checked_append 3136 96 128 (checked_append 3136 32 64 tags3136 (checked_append 3168 32 32 tags3168 tags3200)) (checked_append 3232 64 64 (checked_append 3232 32 32 tags3232 tags3264) (checked_append 3296 32 32 tags3296 tags3328))) (checked_append 3360 96 128 (checked_append 3360 32 64 tags3360 (checked_append 3392 32 32 tags3392 tags3424)) (checked_append 3456 64 64 (checked_append 3456 32 32 tags3456 tags3488) (checked_append 3520 32 32 tags3520 tags3552)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
