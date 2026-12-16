module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 180 through 224
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart180 : (List.range' 180 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart183 : (List.range' 183 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart186 : (List.range' 186 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart189 : (List.range' 189 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart192 : (List.range' 192 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart195 : (List.range' 195 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart198 : (List.range' 198 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart201 : (List.range' 201 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart204 : (List.range' 204 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart207 : (List.range' 207 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart210 : (List.range' 210 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart213 : (List.range' 213 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart216 : (List.range' 216 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart219 : (List.range' 219 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart222 : (List.range' 222 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup0_4 : (List.range' 180 45).all rawCheck=true :=
  (checked_append 180 21 24
    (checked_append 180 9 12
      (checked_append 180 3 6
        rawPart180
        (checked_append 183 3 3 rawPart183 rawPart186))
      (checked_append 189 6 6
        (checked_append 189 3 3 rawPart189 rawPart192)
        (checked_append 195 3 3 rawPart195 rawPart198)))
    (checked_append 201 12 12
      (checked_append 201 6 6
        (checked_append 201 3 3 rawPart201 rawPart204)
        (checked_append 207 3 3 rawPart207 rawPart210))
      (checked_append 213 6 6
        (checked_append 213 3 3 rawPart213 rawPart216)
        (checked_append 219 3 3 rawPart219 rawPart222))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
