module
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagSound
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Binding the stored face tags to the physical winding slots
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem tags1792 : (List.range' 1792 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1824 : (List.range' 1824 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1856 : (List.range' 1856 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1888 : (List.range' 1888 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1920 : (List.range' 1920 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1952 : (List.range' 1952 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1984 : (List.range' 1984 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2016 : (List.range' 2016 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2048 : (List.range' 2048 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2080 : (List.range' 2080 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2112 : (List.range' 2112 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2144 : (List.range' 2144 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2176 : (List.range' 2176 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2208 : (List.range' 2208 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2240 : (List.range' 2240 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2272 : (List.range' 2272 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2304 : (List.range' 2304 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2336 : (List.range' 2336 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2368 : (List.range' 2368 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2400 : (List.range' 2400 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2432 : (List.range' 2432 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2464 : (List.range' 2464 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2496 : (List.range' 2496 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2528 : (List.range' 2528 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2560 : (List.range' 2560 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2592 : (List.range' 2592 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2624 : (List.range' 2624 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags2656 : (List.range' 2656 32).all faceTagValid=true := by decide +kernel
theorem slotTags1792 (i : Nat) (lo : 1792≤i) (hi : i<2688) : faceTagValid i=true := by
  have h : (List.range' 1792 896).all faceTagValid=true :=
    (checked_append 1792 448 448 (checked_append 1792 224 224 (checked_append 1792 96 128 (checked_append 1792 32 64 tags1792 (checked_append 1824 32 32 tags1824 tags1856)) (checked_append 1888 64 64 (checked_append 1888 32 32 tags1888 tags1920) (checked_append 1952 32 32 tags1952 tags1984))) (checked_append 2016 96 128 (checked_append 2016 32 64 tags2016 (checked_append 2048 32 32 tags2048 tags2080)) (checked_append 2112 64 64 (checked_append 2112 32 32 tags2112 tags2144) (checked_append 2176 32 32 tags2176 tags2208)))) (checked_append 2240 224 224 (checked_append 2240 96 128 (checked_append 2240 32 64 tags2240 (checked_append 2272 32 32 tags2272 tags2304)) (checked_append 2336 64 64 (checked_append 2336 32 32 tags2336 tags2368) (checked_append 2400 32 32 tags2400 tags2432))) (checked_append 2464 96 128 (checked_append 2464 32 64 tags2464 (checked_append 2496 32 32 tags2496 tags2528)) (checked_append 2560 64 64 (checked_append 2560 32 32 tags2560 tags2592) (checked_append 2624 32 32 tags2624 tags2656)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
