module
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalShapes
public import ConvexUnfolding.Nets.Tables.ReliefFaceClasses
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Projected velocities at representative chart faces
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem cases96 : (List.range' 96 4).all repFaceCheck=true := physical_face_range 96 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases100 : (List.range' 100 4).all repFaceCheck=true := physical_face_range 100 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases104 : (List.range' 104 4).all repFaceCheck=true := physical_face_range 104 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases108 : (List.range' 108 4).all repFaceCheck=true := physical_face_range 108 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases112 : (List.range' 112 4).all repFaceCheck=true := physical_face_range 112 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases116 : (List.range' 116 4).all repFaceCheck=true := physical_face_range 116 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases120 : (List.range' 120 4).all repFaceCheck=true := physical_face_range 120 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases124 : (List.range' 124 4).all repFaceCheck=true := physical_face_range 124 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases128 : (List.range' 128 4).all repFaceCheck=true := physical_face_range 128 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases132 : (List.range' 132 4).all repFaceCheck=true := physical_face_range 132 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases136 : (List.range' 136 4).all repFaceCheck=true := physical_face_range 136 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases140 : (List.range' 140 4).all repFaceCheck=true := physical_face_range 140 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases144 : (List.range' 144 4).all repFaceCheck=true := physical_face_range 144 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases148 : (List.range' 148 4).all repFaceCheck=true := physical_face_range 148 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases152 : (List.range' 152 4).all repFaceCheck=true := physical_face_range 152 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases156 : (List.range' 156 4).all repFaceCheck=true := physical_face_range 156 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases160 : (List.range' 160 4).all repFaceCheck=true := physical_face_range 160 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases164 : (List.range' 164 4).all repFaceCheck=true := physical_face_range 164 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases168 : (List.range' 168 4).all repFaceCheck=true := physical_face_range 168 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases172 : (List.range' 172 4).all repFaceCheck=true := physical_face_range 172 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases176 : (List.range' 176 4).all repFaceCheck=true := physical_face_range 176 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases180 : (List.range' 180 4).all repFaceCheck=true := physical_face_range 180 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases184 : (List.range' 184 4).all repFaceCheck=true := physical_face_range 184 4 (by decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases188 : (List.range' 188 4).all repFaceCheck=true := physical_face_range 188 4 (by decide +kernel)
theorem representative_faces_96 (i : Nat) (lo : 96≤i) (hi : i<192) : repFaceCheck i=true := by
  have h : (List.range' 96 96).all repFaceCheck=true :=
    (checked_append 96 48 48 (checked_append 96 24 24 (checked_append 96 12 12 (checked_append 96 4 8 cases96 (checked_append 100 4 4 cases100 cases104)) (checked_append 108 4 8 cases108 (checked_append 112 4 4 cases112 cases116))) (checked_append 120 12 12 (checked_append 120 4 8 cases120 (checked_append 124 4 4 cases124 cases128)) (checked_append 132 4 8 cases132 (checked_append 136 4 4 cases136 cases140)))) (checked_append 144 24 24 (checked_append 144 12 12 (checked_append 144 4 8 cases144 (checked_append 148 4 4 cases148 cases152)) (checked_append 156 4 8 cases156 (checked_append 160 4 4 cases160 cases164))) (checked_append 168 12 12 (checked_append 168 4 8 cases168 (checked_append 172 4 4 cases172 cases176)) (checked_append 180 4 8 cases180 (checked_append 184 4 4 cases184 cases188)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
