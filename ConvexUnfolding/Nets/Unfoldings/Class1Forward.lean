module

public import ConvexUnfolding.Nets.Unfoldings.AssemblyDecode
public import ConvexUnfolding.Nets.Unfoldings.ViewValidity
public import ConvexUnfolding.Nets.Unfoldings.ViewRestriction
public import ConvexUnfolding.Nets.Fibers.FwdUa

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Class-1 acceptance on every decoded forward mask

Decoding supplies the two fixed assembly trees. Their exact matched views have
valid routes, and accepted full-mask geometry restricts to each view. Thus the
class-1 X2 implication has no remaining geometry or combinatorial premise.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract (viewMeshA)

theorem class1_forward : Fib.FwdA.Class1FwdSpec Labels.mesh := by
  intro x src hx e sigma beta hdec hsl hsT hbl hc
  have hN := PropW.LocalComb.srcN_pos x src hx
  obtain ⟨l,hl⟩ := AssemblyGraph.decoded_asmData (srcN x) hN e hdec
  rw [Ext.x2_eq_asm,hl]
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨hnd,hbounds,hmatch⟩ := Strong.AsmMatch.asmMatch_body Ext.coeffHeight Labels.body_valid
    x src hx e sigma beta hdec hsl hsT hbl hc l hl d hd
  obtain ⟨hv,hr⟩ := assembly_view_valid x src hx e l hl d hd
  exact view_check_of_check (Labels.mesh x) (Fib.FwdC.fwd (Labels.mesh x) x e sigma beta)
    d.1 d.2 hc hnd hbounds hmatch hv hr

end ConvexUnfolding.SectionJ.Development

#print axioms ConvexUnfolding.SectionJ.Development.class1_forward
