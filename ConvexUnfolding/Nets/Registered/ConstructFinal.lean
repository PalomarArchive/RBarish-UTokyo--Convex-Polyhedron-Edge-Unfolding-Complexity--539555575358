module

public import ConvexUnfolding.Nets.Registered.ConstructWSpec
public import ConvexUnfolding.Nets.Registered.HeightsSpec

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The final registered `constructW` (no hypothesis)

Module `ConvexUnfolding.Nets.Registered.ConstructFinal`.

`constructW := constructWOf Reg3.reliefW Reg3.samplesW`, with REG3's unconditional relief vector and
source samples (`ConvexUnfolding.Nets.Registered.Relief`, `ConvexUnfolding.Nets.Registered.HeightsSpec`). Proved, with no hypothesis:
* **`constructW_spec_all : ∀ H, ConstructSpec constructW H`**;
* **`constructW_polyTime_all : PolyTime constructW`** (every input word).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.SectionI.Interface

/-! ## The final registered construct (REG3's `reliefW` and `samplesW`) -/

/-- **The registered `construct`**, with REG3's unconditional relief and sample programs. -/
def constructW : W → W := constructWOf Reg3.reliefW Reg3.samplesW

theorem samplesW_specR (H : W → Nat) : SamplesWSpec Reg3.samplesW H :=
  fun x src hx => Reg3.samplesW_spec H x src hx

/-- **`ConstructSpec constructW H` for every height function `H`, unconditionally.** -/
theorem constructW_spec_all (H : W → Nat) : ConstructSpec constructW H :=
  constructW_spec Reg3.samplesW H (samplesW_specR H)

/-- **`PolyTime constructW`, on every input.** -/
theorem constructW_polyTime_all : PolyTime constructW :=
  constructW_polyTime Reg3.samplesW Reg3.samplesW_polyTime

end ConvexUnfolding.SectionI.Reg
