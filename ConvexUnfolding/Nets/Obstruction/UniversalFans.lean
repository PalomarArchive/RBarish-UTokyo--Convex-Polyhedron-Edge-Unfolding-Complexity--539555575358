module

public import ConvexUnfolding.Nets.Obstruction.OriginalFanInputs
public import ConvexUnfolding.Nets.Obstruction.FanCoverage

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Unconditional fan branches of the actual weak and strong forward checks
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.SharedCoverage

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib

theorem universal_weak_fans : ForwardWeakFans := by
  intro x src e σ β hfwd _ m mask X hu i j hi hj hij hfan
  obtain ⟨hx,hd,hσ,hT,hβ⟩ := hfwd
  have hr := Labels.forward_route x src hx e σ β hd hσ hT hβ
  exact OriginalFanInputs.weak x src hx _ hr X hu i j hi hj hij hfan

theorem universal_vertex_contacts : Strong.PairClasses.VertexContactSpec Assembly.mesh Assembly.strongExterior := by
  intro x src hx e σ β he hσ hT hβ q hgl hdev hdis f g hf hg hfg _ hv
  have hew : extAccOf Assembly.weakExterior x e=true :=
    Strong.Exterior.extAccOf_strong_weak Assembly.x1Program Ext.asmW Assembly.bodyProgram Ext.asmW_spec x e he
  have hd := Assembly.weakExterior_decodes x src hx e hew
  have hr := Labels.forward_route x src hx e σ β hd hσ hT hβ
  exact OriginalFanInputs.strong x src hx _ hr q hgl hdev hdis f g hf hg hfg hv

/-- The only residual hypothesis for all three forward geometric branches
consists of actual unglued cross-assembly row comparisons. -/
theorem forward_contact_of_unglued (hRows : UngluedPairRows) :
    Fib.UbForwardSpec Assembly.mesh Assembly.weakExterior ∧
    Strong.PairClasses.VertexContactSpec Assembly.mesh Assembly.strongExterior ∧
    Strong.PairClasses.UngluedContactSpec Assembly.mesh Assembly.strongExterior := by
  have inv := AssemblyView.pair_rows_of_cross_assembly (cross_pairs_of_unglued hRows)
  exact ⟨ub_from_forward_fans inv universal_weak_fans,universal_vertex_contacts,strong_unglued_of_rows inv⟩

end ConvexUnfolding.SectionJ.SharedCoverage

#print axioms ConvexUnfolding.SectionJ.SharedCoverage.universal_vertex_contacts
#print axioms ConvexUnfolding.SectionJ.SharedCoverage.forward_contact_of_unglued
