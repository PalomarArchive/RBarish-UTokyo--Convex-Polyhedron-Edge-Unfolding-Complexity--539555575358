module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes00

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 25984 through 26047
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨1104,8,7,2,1,1⟩,.distance 4 84041174051630483475962076876737109035487469078848390063038835823306977454462113656479790575801256578185304707679188266),
  (⟨1104,9,7,2,1,1⟩,.distance 4 84041174051630483475962076876737109035487469078848390063038835823306977454462113656479790575801256578185304707679188266),
  (⟨291,8,7,2,1,2⟩,.lattice Bases.extraAxes0 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨291,9,7,2,1,2⟩,.lattice Bases.extraAxes0 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨291,8,7,2,2,2⟩,.modular [(3,1024),(6,1988586427573257532)]),
  (⟨291,9,7,2,2,2⟩,.modular [(3,1024),(6,1988586427573257532)]),
  (⟨1105,8,7,2,2,2⟩,.distance 4 3794275180128377091639574036764685369161068788713105597839133776983890958548331116),
  (⟨1105,9,7,2,2,2⟩,.distance 4 3794275180128377091639574036764685369161068788713105597839133776983890958548331116),
  (⟨1106,8,7,2,1,1⟩,.modular [(8,485231847884850258803505)]),
  (⟨1106,9,7,2,1,1⟩,.modular [(8,485231847884850258803505)])]
private def g1 : List (RowSpec × Method) := [
  (⟨1106,8,7,2,2,2⟩,.modular [(8,1638378478241357819472520)]),
  (⟨1106,9,7,2,2,2⟩,.modular [(8,1638378478241357819472520)]),
  (⟨1107,8,7,2,1,1⟩,.modular [(3,1310290730832205782116111)]),
  (⟨1107,9,7,2,1,1⟩,.modular [(3,1310290730832205782116111)]),
  (⟨1107,8,7,2,2,2⟩,.modular [(3,567593932590182150391895)]),
  (⟨1107,9,7,2,2,2⟩,.modular [(3,567593932590182150391895)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 25984 64 8120950802214275462230699534679648847663468545224657947464564580289150522541278027985426237829736867985431577493568 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part406 (i : Nat) (lo : 25984≤i) (hi : i<26048) : CachedGap i :=
  block_sound 25984 64 8120950802214275462230699534679648847663468545224657947464564580289150522541278027985426237829736867985431577493568 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
