module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1856 through 1919
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨835,32,19,5,4,5⟩,.modular [(4,21308511053056462423344809)]),
  (⟨835,33,19,5,4,5⟩,.modular [(3,64627640144873586033305)]),
  (⟨836,20,31,5,4,5⟩,.modular [(3,70169666605416185495276)]),
  (⟨836,21,31,5,4,5⟩,.modular [(4,13303567178075350913993406)]),
  (⟨836,32,19,5,4,5⟩,.modular [(4,13303567178075350913993406)]),
  (⟨836,33,19,5,4,5⟩,.modular [(3,70169666605416185495276)]),
  (⟨837,20,31,5,4,5⟩,.modular [(3,36461528434274094942732)]),
  (⟨837,21,31,5,4,5⟩,.modular [(4,3646458312293083768959689)]),
  (⟨837,32,19,5,4,5⟩,.modular [(4,3646458312293083768959689)]),
  (⟨837,33,19,5,4,5⟩,.modular [(3,36461528434274094942732)]),
  (⟨388,20,31,5,4,5⟩,.modular [(3,136719629090592870554036)]),
  (⟨388,21,31,5,4,5⟩,.modular [(4,29221485553322838438257703)]),
  (⟨388,32,19,5,4,5⟩,.modular [(4,29221485553322838438257703)]),
  (⟨388,33,19,5,4,5⟩,.modular [(3,136719629090592870554036)])]
private def g1 : List (RowSpec × Method) := [
  (⟨843,20,31,5,4,5⟩,.modular [(3,39469080686075401149747)]),
  (⟨843,21,31,5,4,5⟩,.modular [(4,15219896246652915053759412)]),
  (⟨843,32,19,5,4,5⟩,.modular [(4,15219896246652915053759412)]),
  (⟨843,33,19,5,4,5⟩,.modular [(3,39469080686075401149747)]),
  (⟨838,20,31,5,4,5⟩,.modular [(3,40606060271113063667304)]),
  (⟨838,21,31,5,4,5⟩,.modular [(4,28198483757248095634647382)]),
  (⟨838,32,19,5,4,5⟩,.modular [(4,28198483757248095634647382)]),
  (⟨838,33,19,5,4,5⟩,.modular [(3,40606060271113063667304)]),
  (⟨839,20,31,5,4,5⟩,.modular [(8,348629619984075863776060)]),
  (⟨839,21,31,5,4,5⟩,.modular [(4,11257411693988083786530068)]),
  (⟨839,32,19,5,4,5⟩,.modular [(4,11257411693988083786530068)]),
  (⟨839,33,19,5,4,5⟩,.modular [(8,348629619984075863776060)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1856 64 15626094690508932913850259105623165697260171294997678907524465834735338342076486152392163346768244670794950215204928 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part029 (i : Nat) (lo : 1856≤i) (hi : i<1920) : CachedGap i :=
  block_sound 1856 64 15626094690508932913850259105623165697260171294997678907524465834735338342076486152392163346768244670794950215204928 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
