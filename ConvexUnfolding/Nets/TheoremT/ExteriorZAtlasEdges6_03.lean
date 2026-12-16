module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 6, edges 308 through 384
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_308 : partCheck (edgeCheck 6) 308 2=true :=
  grouped_part 6 308 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_310 : partCheck (edgeCheck 6) 310 2=true :=
  grouped_part 6 310 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_312 : partCheck (edgeCheck 6) 312 2=true :=
  grouped_part 6 312 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_314 : partCheck (edgeCheck 6) 314 3=true :=
  grouped_part 6 314 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_317 : partCheck (edgeCheck 6) 317 2=true :=
  grouped_part 6 317 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_319 : partCheck (edgeCheck 6) 319 2=true :=
  grouped_part 6 319 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_321 : partCheck (edgeCheck 6) 321 10=true :=
  grouped_part 6 321 10 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_331 : partCheck (edgeCheck 6) 331 54=true :=
  grouped_part 6 331 54 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_6_3 (z : Nat) (hlo : 308≤z) (hhi : z<385) : edgeCheck 6 z=true := by
  by_cases h0 : z<310
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_308 z (by omega) h0
  by_cases h1 : z<312
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_310 z (by omega) h1
  by_cases h2 : z<314
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_312 z (by omega) h2
  by_cases h3 : z<317
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_314 z (by omega) h3
  by_cases h4 : z<319
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_317 z (by omega) h4
  by_cases h5 : z<321
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_319 z (by omega) h5
  by_cases h6 : z<331
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_321 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_6_331 z (by omega) hhi

#print axioms edgeCheck_block_6_3
end ConvexUnfolding.SectionK.ExteriorAtlas
