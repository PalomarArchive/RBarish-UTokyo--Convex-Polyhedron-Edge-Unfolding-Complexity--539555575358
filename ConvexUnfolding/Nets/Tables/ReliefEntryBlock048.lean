module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 3072 through 3135
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨28,5,4,1,6,6⟩,.distance 4 798843044322275810390914506770695138024742952387752299157391912863),
  (⟨28,6,4,1,6,6⟩,.distance 4 798843044322275810390914506770695138024742952387752299157391912863),
  (⟨29,5,4,1,0,0⟩,.modular [(3,2858014696981806771112266)]),
  (⟨29,6,4,1,0,0⟩,.distance 4 2006653190084431352331352962959246326810525582575391625946587711255670917591688606920284231132885570323070194),
  (⟨29,5,4,1,5,5⟩,.modular [(3,1744168294606710967493342)]),
  (⟨29,6,4,1,5,5⟩,.modular [(3,1744168294606710967493342)]),
  (⟨29,5,4,1,6,6⟩,.distance 4 479105205280181269143026692023576373841502491534112287400957012745),
  (⟨29,6,4,1,6,6⟩,.distance 4 479105205280181269143026692023576373841502491534112287400957012745),
  (⟨30,5,4,1,5,5⟩,.modular [(3,613030330141168003383584)]),
  (⟨30,6,4,1,5,5⟩,.modular [(3,613030330141168003383584)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 3072 64 5619236048521215106219749630663538919417668256882925504109918756578936872195393387389462262576544980034059722031168 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part048 (i : Nat) (lo : 3072≤i) (hi : i<3136) : CachedGap i :=
  block_sound 3072 64 5619236048521215106219749630663538919417668256882925504109918756578936872195393387389462262576544980034059722031168 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
