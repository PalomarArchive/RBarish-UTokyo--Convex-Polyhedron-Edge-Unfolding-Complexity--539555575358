module

public import ConvexUnfolding.Nets.Tables.Final
public import ConvexUnfolding.Nets.PropW.Instance
public import ConvexUnfolding.Nets.Assembly.AsmProgram
public import ConvexUnfolding.Nets.Validation.RefRows
public import ConvexUnfolding.Nets.Canonical.ConBody
public import ConvexUnfolding.Nets.Canonical.DecodeE0
public import ConvexUnfolding.Nets.Fibers.FiberReduction

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Concrete assembly parameters

The inherited constructor, targets, source count and complexity framework are unchanged.
These are concrete specializations of inherited theorems. The additive programs use
the proved quadratic annotation budget. Their meanings follow unconditionally
from the actual register-coverage theorem. The geometric hardness obligations
remain explicit. This module does not establish either global classification.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Assembly

open Complexity
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface

noncomputable section

def height : W → Nat := Ext.coeffHeight
def data : W → BinaryTarget.Data := Con.bodyData height
def mesh : W → MaskAdapter.Mesh := fun x => meshOf (data x)
def geo : W → W → Bool := CanB.geoCon height
def bodyProgram : W → W := Registered.bodyWQ
def x1Program : W → W := Registered.x1WQ
def weakExterior : W → W :=
  Ext.extWOfP x1Program (Ext.x2WOf Ext.asmW) bodyProgram

/-- The all-input observation of the actual registered X1 program. -/
def x1Observation (x e : W) : Bool :=
  (x1Program (pairWords x e)).headD false

theorem x1Observation_spec (x e : W) :
    (x1Program (pairWords x e)).headD false = x1Observation x e := rfl

theorem height_pos (x : W) : 1 ≤ height x := Ext.coeffHeight_pos x

theorem body_polyTime : PolyTime bodyProgram := Registered.bodyWQ_polyTime

theorem x1_polyTime : PolyTime x1Program := Registered.x1WQ_polyTime

theorem body_meaning :
    BodyMeaning bodyProgram Reg.encodeData data :=
  Registered.bodyWQ_meaning_final

theorem x1_geometric
    (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src) (e : W) :
    x1Observation x e = Ext.x1 height x e :=
  Registered.x1ObservationQ_geometric_final x src hx e

theorem canonical_x1_observation
    (hX1 : ∀ x src, BinarySource.parse x = some src → Ext.x1 height x CanB.e0 = true) :
    ∀ x src, BinarySource.parse x = some src → x1Observation x CanB.e0 = true := by
  intro x src hx
  rw [x1_geometric x src hx CanB.e0]
  exact hX1 x src hx

theorem weakExterior_polyTime : PolyTime weakExterior :=
  Ext.extWOfP_polyTime x1Program (Ext.x2WOf Ext.asmW) bodyProgram
    x1_polyTime (Ext.x2WOf_polyTime Ext.asmW Ext.asmW_polyTime) body_polyTime

theorem body_valid : TheoremVSpec data := Val.theoremV height height_pos

theorem body_check : CheckSpec mesh geo := CanB.check_spec_con height body_valid

theorem body_edgeCount : Fib.EdgeCountSpec mesh :=
  Fib.edgeCount_of_theoremV data body_valid

theorem weakExterior_decodes : ExtDecodes weakExterior :=
  Ext.extWOfP_decodes x1Program (Ext.x2WOf Ext.asmW) bodyProgram

theorem body_parse :
    ∀ x src, BinarySource.parse x = some src →
      BinaryTarget.parseMesh (bodyProgram x) = some (mesh x) :=
  hParse_of_contract bodyProgram Reg.encodeData data Reg.encodeData_spec body_meaning body_valid

end
end ConvexUnfolding.SectionJ.Assembly

#print axioms ConvexUnfolding.SectionJ.Assembly.body_valid
#print axioms ConvexUnfolding.SectionJ.Assembly.body_check
#print axioms ConvexUnfolding.SectionJ.Assembly.weakExterior_polyTime
#print axioms ConvexUnfolding.SectionJ.Assembly.body_meaning
#print axioms ConvexUnfolding.SectionJ.Assembly.x1_geometric
