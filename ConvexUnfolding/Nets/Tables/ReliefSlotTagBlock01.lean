module
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagSound
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Binding the stored face tags to the physical winding slots
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem tags896 : (List.range' 896 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags928 : (List.range' 928 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags960 : (List.range' 960 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags992 : (List.range' 992 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1024 : (List.range' 1024 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1056 : (List.range' 1056 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1088 : (List.range' 1088 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1120 : (List.range' 1120 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1152 : (List.range' 1152 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1184 : (List.range' 1184 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1216 : (List.range' 1216 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1248 : (List.range' 1248 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1280 : (List.range' 1280 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1312 : (List.range' 1312 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1344 : (List.range' 1344 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1376 : (List.range' 1376 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1408 : (List.range' 1408 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1440 : (List.range' 1440 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1472 : (List.range' 1472 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1504 : (List.range' 1504 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1536 : (List.range' 1536 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1568 : (List.range' 1568 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1600 : (List.range' 1600 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1632 : (List.range' 1632 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1664 : (List.range' 1664 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1696 : (List.range' 1696 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1728 : (List.range' 1728 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags1760 : (List.range' 1760 32).all faceTagValid=true := by decide +kernel
theorem slotTags896 (i : Nat) (lo : 896≤i) (hi : i<1792) : faceTagValid i=true := by
  have h : (List.range' 896 896).all faceTagValid=true :=
    (checked_append 896 448 448 (checked_append 896 224 224 (checked_append 896 96 128 (checked_append 896 32 64 tags896 (checked_append 928 32 32 tags928 tags960)) (checked_append 992 64 64 (checked_append 992 32 32 tags992 tags1024) (checked_append 1056 32 32 tags1056 tags1088))) (checked_append 1120 96 128 (checked_append 1120 32 64 tags1120 (checked_append 1152 32 32 tags1152 tags1184)) (checked_append 1216 64 64 (checked_append 1216 32 32 tags1216 tags1248) (checked_append 1280 32 32 tags1280 tags1312)))) (checked_append 1344 224 224 (checked_append 1344 96 128 (checked_append 1344 32 64 tags1344 (checked_append 1376 32 32 tags1376 tags1408)) (checked_append 1440 64 64 (checked_append 1440 32 32 tags1440 tags1472) (checked_append 1504 32 32 tags1504 tags1536))) (checked_append 1568 96 128 (checked_append 1568 32 64 tags1568 (checked_append 1600 32 32 tags1600 tags1632)) (checked_append 1664 64 64 (checked_append 1664 32 32 tags1664 tags1696) (checked_append 1728 32 32 tags1728 tags1760)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
