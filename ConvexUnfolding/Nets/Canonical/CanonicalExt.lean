module

public import ConvexUnfolding.Nets.Canonical.Canonical
public import ConvexUnfolding.Nets.Exterior.ExtAcceptance
public import ConvexUnfolding.Nets.Body.Defs

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem B for the exterior decider and the constructed body

Instantiates `ConvexUnfolding.Nets.Canonical.Canonical` with the exterior decider of
`ConvexUnfolding.Nets.Exterior.ExtAcceptance` (`Ext.extWOfP x1W x2W bodyW`, `Ext.extWOfP_meaning`,
`Ext.decode_indep`, `Ext.x2`; X1 is a parameter `x1` with its registered program `x1W`) and the
constructed body `Con.bodyData H` (`ConvexUnfolding.Nets.Body.Defs`).

Proved here: `canonical_extWOfP`: `Interface.CanonicalSpec (Ext.extWOfP x1W x2W bodyW)` from

* `h1`, `h2`: the meaning of the two registered parameter programs (hypotheses of the decider);
* `hParse`: `parseMesh (bodyW x) = some (meshOf (Con.bodyData H x))` on valid words (follows from
  `Interface.hParse_of_contract`, the encoder, `bodyW_meaning` and Theorem V);
* `hDec`: `decode 1 e0 = true`;
* `hX1`: Proposition C, `x1 x e0 = true` (X1 is a parameter here);
* `hX2`: Proposition W, `Ext.x2 (meshOf (Con.bodyData H x)) (srcN x) e0 = true`.

With `Ext.extWOf` taken as `extWOfP x1W x2W` for concrete programs, `CanB.canonical`
is this theorem with those arguments. Nothing about X1 or X2 is proved here.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionH.CountingExterior
open Complexity

theorem canonical_extWOfP (H : W → Nat) (x1 : W → W → Bool) (x1W x2W bodyW : W → W)
    (h1 : ∀x e, (x1W (pairWords x e)).headD false=x1 x e)
    (h2 : ∀x bits e, (x2W (pairWords x (pairWords bits e))).headD false=
      (match BinaryTarget.parseMesh bits with | some m => Ext.x2 m (srcN x) e | none => false))
    (hParse : ∀x src, BinarySource.parse x=some src →
      BinaryTarget.parseMesh (bodyW x)=some (meshOf (Con.bodyData H x)))
    (hDec : ExteriorDecode.decode 1 e0=true)
    (hX1 : ∀x src, BinarySource.parse x=some src → x1 x e0=true)
    (hX2 : ∀x src, BinarySource.parse x=some src → Ext.x2 (meshOf (Con.bodyData H x)) (srcN x) e0=true) :
    CanonicalSpec (Ext.extWOfP x1W x2W bodyW) := by
  refine canonical_of_x1x2 _ bodyW x1 Ext.x2 (fun x => meshOf (Con.bodyData H x)) ?_ hParse ?_ hX1 hX2
  · intro x src e hp
    rw [Ext.extWOfP_meaning x1 x1W x2W bodyW h1 h2 x src e hp]
    rfl
  · intro N hN
    rw [Ext.decode_indep N hN]
    exact hDec

end ConvexUnfolding.SectionI.CanB
