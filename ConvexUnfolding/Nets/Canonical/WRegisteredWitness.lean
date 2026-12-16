module

public import ConvexUnfolding.Nets.Canonical.DecodeE0
public import ConvexUnfolding.Nets.Assembly.AsmProgram
public import ConvexUnfolding.Nets.Strong.StrongExterior

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A fixed exterior word in the literal weak and strong registered checkers
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionH.Reduction.Geometry
open Complexity

theorem w_program_e0 (body prog : W → W) (obs : W → W → Bool)
    (hobs : ∀ x e, (prog (pairWords x e)).headD false=obs x e)
    (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) (mesh : MaskAdapter.Mesh)
    (hp : BinaryTarget.parseMesh (body x)=some mesh) (hn : 1≤srcN x) (h1 : obs x CanB.e0=true)
    (h2 : Ext.x2 mesh (srcN x) CanB.e0=true ∧ Strong.Exterior.x2Plus mesh (srcN x) CanB.e0=true) :
    extAccOf (Ext.extWOfP prog (Ext.x2WOf Ext.asmW) body) x CanB.e0=true ∧
    extAccOf (Strong.Exterior.extWSOf prog Ext.asmW body) x CanB.e0=true := by
  have hd := CanB.decode_e0_all (srcN x) hn
  constructor
  · rw [Ext.extWOfP_meaning obs prog (Ext.x2WOf Ext.asmW) body hobs
      (Ext.x2WOf_meaning Ext.asmW Ext.asmW_spec) x src CanB.e0 hx]
    simp only [Ext.accP,hd,h1,hp,Bool.true_and]
    exact h2.1
  · rw [Strong.Exterior.extWSOf_meaning obs prog Ext.asmW body hobs Ext.asmW_spec x src CanB.e0 hx]
    simp only [Strong.Exterior.accPS,hd,h1,hp,Bool.true_and]
    exact h2.2

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_program_e0
