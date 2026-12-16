module
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagSound
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Binding the stored face tags to the physical winding slots
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem tags0 : (List.range' 0 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags32 : (List.range' 32 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags64 : (List.range' 64 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags96 : (List.range' 96 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags128 : (List.range' 128 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags160 : (List.range' 160 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags192 : (List.range' 192 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags224 : (List.range' 224 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags256 : (List.range' 256 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags288 : (List.range' 288 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags320 : (List.range' 320 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags352 : (List.range' 352 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags384 : (List.range' 384 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags416 : (List.range' 416 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags448 : (List.range' 448 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags480 : (List.range' 480 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags512 : (List.range' 512 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags544 : (List.range' 544 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags576 : (List.range' 576 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags608 : (List.range' 608 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags640 : (List.range' 640 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags672 : (List.range' 672 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags704 : (List.range' 704 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags736 : (List.range' 736 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags768 : (List.range' 768 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags800 : (List.range' 800 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags832 : (List.range' 832 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags864 : (List.range' 864 32).all faceTagValid=true := by decide +kernel
theorem slotTags0 (i : Nat) (lo : 0≤i) (hi : i<896) : faceTagValid i=true := by
  have h : (List.range' 0 896).all faceTagValid=true :=
    (checked_append 0 448 448 (checked_append 0 224 224 (checked_append 0 96 128 (checked_append 0 32 64 tags0 (checked_append 32 32 32 tags32 tags64)) (checked_append 96 64 64 (checked_append 96 32 32 tags96 tags128) (checked_append 160 32 32 tags160 tags192))) (checked_append 224 96 128 (checked_append 224 32 64 tags224 (checked_append 256 32 32 tags256 tags288)) (checked_append 320 64 64 (checked_append 320 32 32 tags320 tags352) (checked_append 384 32 32 tags384 tags416)))) (checked_append 448 224 224 (checked_append 448 96 128 (checked_append 448 32 64 tags448 (checked_append 480 32 32 tags480 tags512)) (checked_append 544 64 64 (checked_append 544 32 32 tags544 tags576) (checked_append 608 32 32 tags608 tags640))) (checked_append 672 96 128 (checked_append 672 32 64 tags672 (checked_append 704 32 32 tags704 tags736)) (checked_append 768 64 64 (checked_append 768 32 32 tags768 tags800) (checked_append 832 32 32 tags832 tags864)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
