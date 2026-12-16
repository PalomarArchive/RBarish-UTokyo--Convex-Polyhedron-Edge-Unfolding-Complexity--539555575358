module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 315 through 359
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart315 : (List.range' 315 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart318 : (List.range' 318 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart321 : (List.range' 321 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart324 : (List.range' 324 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart327 : (List.range' 327 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart330 : (List.range' 330 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart333 : (List.range' 333 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart336 : (List.range' 336 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart339 : (List.range' 339 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart342 : (List.range' 342 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart345 : (List.range' 345 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart348 : (List.range' 348 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart351 : (List.range' 351 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart354 : (List.range' 354 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart357 : (List.range' 357 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup1_2 : (List.range' 315 45).all rawCheck=true :=
  (checked_append 315 21 24
    (checked_append 315 9 12
      (checked_append 315 3 6
        rawPart315
        (checked_append 318 3 3 rawPart318 rawPart321))
      (checked_append 324 6 6
        (checked_append 324 3 3 rawPart324 rawPart327)
        (checked_append 330 3 3 rawPart330 rawPart333)))
    (checked_append 336 12 12
      (checked_append 336 6 6
        (checked_append 336 3 3 rawPart336 rawPart339)
        (checked_append 342 3 3 rawPart342 rawPart345))
      (checked_append 348 6 6
        (checked_append 348 3 3 rawPart348 rawPart351)
        (checked_append 354 3 3 rawPart354 rawPart357))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
