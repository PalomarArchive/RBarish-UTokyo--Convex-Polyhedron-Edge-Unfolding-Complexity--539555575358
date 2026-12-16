module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 0, edges 228 through 271
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_228 : partCheck (edgeCheck 0) 228 5=true :=
  grouped_part 0 228 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_233 : partCheck (edgeCheck 0) 233 14=true :=
  grouped_part 0 233 14 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_247 : partCheck (edgeCheck 0) 247 6=true :=
  grouped_part 0 247 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_253 : partCheck (edgeCheck 0) 253 7=true :=
  grouped_part 0 253 7 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_260 : partCheck (edgeCheck 0) 260 4=true :=
  grouped_part 0 260 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_264 : partCheck (edgeCheck 0) 264 3=true :=
  grouped_part 0 264 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_267 : partCheck (edgeCheck 0) 267 2=true :=
  grouped_part 0 267 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_269 : partCheck (edgeCheck 0) 269 3=true :=
  grouped_part 0 269 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_0_2 (z : Nat) (hlo : 228≤z) (hhi : z<272) : edgeCheck 0 z=true := by
  by_cases h0 : z<233
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_228 z (by omega) h0
  by_cases h1 : z<247
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_233 z (by omega) h1
  by_cases h2 : z<253
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_247 z (by omega) h2
  by_cases h3 : z<260
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_253 z (by omega) h3
  by_cases h4 : z<264
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_260 z (by omega) h4
  by_cases h5 : z<267
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_264 z (by omega) h5
  by_cases h6 : z<269
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_267 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_0_269 z (by omega) hhi

#print axioms edgeCheck_block_0_2
end ConvexUnfolding.SectionK.ExteriorAtlas
