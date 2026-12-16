module

public import ConvexUnfolding.Nets.PropW.Program
public import ConvexUnfolding.Nets.Registered.Specs
public import ConvexUnfolding.Nets.Registered.Adapters

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered X1 with REG2's vertex lookup and REG3's labels

`x1W' constructW budE := x1WOf constructW (Reg2.vertWOf Reg3.labelsW) budE`. **Proved:**
`x1W'_polyTime` (given `PolyTime constructW`, `PolyTime budE`) and `x1W'_meaning` (given
`Reg.ConstructSpec constructW Ext.coeffHeight` and `X1W.X1RefFit constructW budE`); the vertex
hypotheses are discharged by REG2's `vertWOf_spec'`/`vertWOf_polyTime` and REG3's
`labelsW_specU`/`labelsW_polyTime`. Remaining parameters: REG's `constructW` and the budget `budE`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Ext

open Complexity
open ConvexUnfolding.SectionI.Interface (W srcN)

def x1W' (constructW budE : W → W) : W → W := x1WOf constructW (Reg2.vertWOf Reg3.labelsW) budE

theorem x1W'_polyTime (constructW budE : W → W) (hc : PolyTime constructW) (hb : PolyTime budE) :
    PolyTime (x1W' constructW budE) :=
  x1WOf_polyTime _ _ _ hc (Reg2.vertWOf_polyTime _ Reg3.labelsW_polyTime) hb

theorem x1W'_meaning (constructW budE : W → W) (hc : Reg.ConstructSpec constructW coeffHeight)
    (hf : X1W.X1RefFit constructW budE) :
    ∀ x src, BinarySource.parse x=some src → ∀ e,
      (x1W' constructW budE (pairWords x e)).headD false=x1 coeffHeight x e :=
  x1WOf_meaning _ _ _ hc (Reg2.vertWOf_spec' _ Reg3.labelsW_specU) hf

end ConvexUnfolding.SectionI.Ext
