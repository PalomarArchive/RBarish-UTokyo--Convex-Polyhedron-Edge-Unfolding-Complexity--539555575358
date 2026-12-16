module
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagSound
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Binding the stored face tags to the physical winding slots
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem tags4480 : (List.range' 4480 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4512 : (List.range' 4512 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4544 : (List.range' 4544 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4576 : (List.range' 4576 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4608 : (List.range' 4608 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4640 : (List.range' 4640 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4672 : (List.range' 4672 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4704 : (List.range' 4704 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4736 : (List.range' 4736 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4768 : (List.range' 4768 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4800 : (List.range' 4800 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4832 : (List.range' 4832 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4864 : (List.range' 4864 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4896 : (List.range' 4896 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4928 : (List.range' 4928 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4960 : (List.range' 4960 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags4992 : (List.range' 4992 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags5024 : (List.range' 5024 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags5056 : (List.range' 5056 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags5088 : (List.range' 5088 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags5120 : (List.range' 5120 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags5152 : (List.range' 5152 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags5184 : (List.range' 5184 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags5216 : (List.range' 5216 32).all faceTagValid=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem tags5248 : (List.range' 5248 6).all faceTagValid=true := by decide +kernel
theorem slotTags4480 (i : Nat) (lo : 4480≤i) (hi : i<5254) : faceTagValid i=true := by
  have h : (List.range' 4480 774).all faceTagValid=true :=
    (checked_append 4480 384 390 (checked_append 4480 192 192 (checked_append 4480 96 96 (checked_append 4480 32 64 tags4480 (checked_append 4512 32 32 tags4512 tags4544)) (checked_append 4576 32 64 tags4576 (checked_append 4608 32 32 tags4608 tags4640))) (checked_append 4672 96 96 (checked_append 4672 32 64 tags4672 (checked_append 4704 32 32 tags4704 tags4736)) (checked_append 4768 32 64 tags4768 (checked_append 4800 32 32 tags4800 tags4832)))) (checked_append 4864 192 198 (checked_append 4864 96 96 (checked_append 4864 32 64 tags4864 (checked_append 4896 32 32 tags4896 tags4928)) (checked_append 4960 32 64 tags4960 (checked_append 4992 32 32 tags4992 tags5024))) (checked_append 5056 96 102 (checked_append 5056 32 64 tags5056 (checked_append 5088 32 32 tags5088 tags5120)) (checked_append 5152 64 38 (checked_append 5152 32 32 tags5152 tags5184) (checked_append 5216 32 6 tags5216 tags5248)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
