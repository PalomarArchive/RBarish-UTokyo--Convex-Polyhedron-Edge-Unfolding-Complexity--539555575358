module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes01
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix00
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix05

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 7424 through 7487
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨348,26,25,6,4,4⟩,.distance 4 8612086108743205829389320342351183957248539933920443116070320562706177373232731),
  (⟨348,27,25,6,4,4⟩,.modular [(3,1)]),
  (⟨348,26,28,6,4,4⟩,.distance 4 8612086108743205829389320342351183957248539933920443116070320562706177373232731),
  (⟨348,27,28,6,4,4⟩,.modular [(3,1)]),
  (⟨348,26,34,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,27,34,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,26,25,6,6,6⟩,.distance 4 9527906273786276976974489008089509933055),
  (⟨348,27,25,6,6,6⟩,.distance 4 9527906273786276976974489008089509933055),
  (⟨291,26,37,6,4,5⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733),(6,60),(10,1)]),
  (⟨291,27,37,6,4,5⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733),(6,60),(10,1)]),
  (⟨291,26,34,6,4,5⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733),(6,60),(10,1)]),
  (⟨291,27,34,6,4,5⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733),(6,60),(10,1)]),
  (⟨291,38,25,6,4,5⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733),(6,60),(10,1)]),
  (⟨291,39,25,6,4,5⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733),(6,60),(10,1)]),
  (⟨291,35,25,6,4,5⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733),(6,60),(10,1)]),
  (⟨291,36,25,6,4,5⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733),(6,60),(10,1)])]
private def g1 : List (RowSpec × Method) := [
  (⟨291,26,37,6,4,4⟩,.lattice Bases.axes14 [3,0,1,2,4,5,6,7,8] 6),
  (⟨291,27,37,6,4,4⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733)]),
  (⟨291,26,473,6,4,4⟩,.lattice Bases.axes14 [3,0,1,2,4,5,6,7,8] 6),
  (⟨291,27,473,6,4,4⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733)]),
  (⟨291,26,25,6,4,4⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733)]),
  (⟨291,27,25,6,4,4⟩,.lattice Bases.axes14 [3,0,1,2,4,5,6,7,8] 6),
  (⟨291,29,37,6,4,4⟩,.lattice Bases.axes14 [3,0,1,2,4,5,6,7,8] 6),
  (⟨291,30,37,6,4,4⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733)]),
  (⟨291,38,25,6,4,4⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733)]),
  (⟨291,39,25,6,4,4⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733)]),
  (⟨291,38,28,6,4,4⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733)]),
  (⟨291,39,28,6,4,4⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733)])]
private def g2 : List (RowSpec × Method) := [
  (⟨291,38,37,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,39,37,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,38,473,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,39,473,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,38,25,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,39,25,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,35,37,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,36,37,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,38,34,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,39,34,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4)]
private def rows : List (RowSpec × Method) := g0++(g1++(g2))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 7424 64 23130017113008028178644809312339949853176760164968248954464432664773159860358579353845906944610523311116157966352448 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p2 : rowsOK g2=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 (rowsOK_append _ _ p1 p2))

theorem part116 (i : Nat) (lo : 7424≤i) (hi : i<7488) : CachedGap i :=
  block_sound 7424 64 23130017113008028178644809312339949853176760164968248954464432664773159860358579353845906944610523311116157966352448 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
