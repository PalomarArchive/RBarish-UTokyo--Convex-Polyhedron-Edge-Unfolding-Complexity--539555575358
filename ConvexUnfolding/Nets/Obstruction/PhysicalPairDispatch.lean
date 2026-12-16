module
public import ConvexUnfolding.Nets.Obstruction.PhysicalRowSpecs
public import ConvexUnfolding.Nets.TheoremT.AllSourcePairs
public import ConvexUnfolding.Nets.Unfoldings.ExteriorAssemblyClass
public import ConvexUnfolding.Nets.Fibers.ForwardUa
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Partition of the physical pair proof by original face labels
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.FacePairs
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionH.Reduction.Geometry ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.SharedCoverage
open ConvexUnfolding.SectionK.SourceSpokes ConvexUnfolding.SectionK.MixedFaces
noncomputable section

theorem paid_swap (x e : W) (m : Mesh) (M : W) (X Lay : Fib.RLayout) (V : Fib.RField) (i j : Nat)
    (h : PaidPair x e m M X Lay V j i) : PaidPair x e m M X Lay V i j := by
  rcases h with h|h|h|h
  · exact Or.inl ⟨FwdB.disj_symm _ _ h.1,fun he p hp hq => h.2 he p hq hp⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (reverse_fan _ _ _ _ h)))

theorem unglued_swap (m : Mesh) (M : W) (hm : MeshValid m) (f g : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length)
    (h : Strong.PairClasses.Unglued m M f g) : Strong.PairClasses.Unglued m M g f := by
  constructor
  · rintro ⟨i,hi,hb,he⟩
    exact h.1 ⟨i,hi,hb,Or.comm.mp he⟩
  · intro k
    cases he : Strong.MeshGlue.meshGlueB m M g f k.val with
    | false => rfl
    | true =>
      obtain ⟨d,hd,hr⟩ := (Strong.GluedPart.meshGlueB_iff m M hm g f k.val hg hf k.isLt).mp he
      have hm' := (Strong.GluedPart.meshGlueB_iff m M hm f g d hf hg hd).mpr ⟨k.val,k.isLt,.symm hr⟩
      have hn := h.2 ⟨d,hd⟩
      rw [hm'] at hn; cases hn

theorem same_asm_swap {N : Nat} {e : W} {f g : Nat} (h : Strong.PairClasses.SameAsm N e f g) :
    Strong.PairClasses.SameAsm N e g f := by
  obtain ⟨l,hl,d,hd,hf,hg⟩ := h
  exact ⟨l,hl,d,hd,hg,hf⟩

/-- A strict certificate for each source/exterior pair with no common root. -/
def StrictMixedRows : Prop :=
  ∀ (x : W) (src : BinarySource.Source) (e σ β : W), Fib.DecodedForward x src e σ β →
    ∀ (Lay : Fib.RLayout) (V : Fib.RField),
      Fib.ReferenceBound x (FwdC.fwd (Labels.mesh x) x e σ β) Lay V →
      ∀ f g, f≤2*srcN x → g<1797 → NoCommonRoot (srcN x) f g →
        let M := FwdC.fwd (Labels.mesh x) x e σ β
        let i := Labels.faceInTree x M f
        let j := exteriorTreeFace x M g
        FwdB.CertAny Lay V (SectionI.TheoremT.AdmW 4) i j (sideGap x) (rowGap x) ∨
        FwdB.CertAny Lay V (SectionI.TheoremT.AdmW 4) j i (sideGap x) (rowGap x)

theorem dispatch_physical_pairs (strictMixed : StrictMixedRows) (roots : SharedRootRows) (outer : ExteriorCrossRows) : PhysicalCrossPairs := by
  intro x src e σ β hfwd he X Lay V C Γ m M hD hBound hC hΓ i j hi hj hij hs hu
  let fi := Labels.faceInTree x M
  let fe := exteriorTreeFace x M
  let orig := FwdB2.mfOf m M
  have route := Labels.forward_route x src hfwd.1 e σ β hfwd.2.1 hfwd.2.2.1 hfwd.2.2.2.1 hfwd.2.2.2.2
  have orig_lt (a : Nat) (ha : a<CT.trF m M) : orig a<m.faces.length :=
    (route.2.2.2.2.2.2.1 a (by simpa only [CT.trF,CT.trIn,records_length] using ha)).1
  have mixed (f g : Nat) (hf : f≤2*srcN x) (hg : g<1797)
      (hs : ¬Strong.PairClasses.SameAsm (srcN x) e (orig (fi f)) (orig (fe g)))
      (hu : Strong.PairClasses.Unglued m M (orig (fi f)) (orig (fe g))) : PaidPair x e m M X Lay V (fi f) (fe g) := by
    by_cases hh : NoCommonRoot (srcN x) f g
    · rcases strictMixed x src e σ β hfwd Lay V hD.2 f g hf hg hh with h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact roots x src e σ β X Lay V C Γ hfwd he hD hBound hC hΓ f g hf hg hh hs hu
  rcases checker_face_parts x src hfwd.1 M route i hi with ⟨f,hf,rfl⟩|⟨f,hf,rfl⟩ <;>
    rcases checker_face_parts x src hfwd.1 M route j hj with ⟨g,hg,rfl⟩|⟨g,hg,rfl⟩
  · rcases all_source_pairs x src e σ β hfwd Lay V hD.2 f g hf hg (fun eq => hij (congrArg fi eq)) with h|h|h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact mixed f g hf hg hs hu
  · exact paid_swap _ _ _ _ _ _ _ _ _ (mixed g f hg hf (fun h => hs (same_asm_swap h))
      (unglued_swap m M (Labels.mesh_valid x src hfwd.1) _ _ (orig_lt _ hi) (orig_lt _ hj) hu))
  · have hx1 := ((FwdA.acc_iff Assembly.weakExterior (Ext.x1 Ext.coeffHeight) Assembly.bodyProgram Labels.mesh
        (fun x src hx e => Registered.weakExteriorQ_meaning_final x src e hx) Assembly.body_parse x src hfwd.1 e).mp he).2.1
    exact outer x src e σ β X Lay V C Γ hfwd he hD hBound hC hΓ f g hf hg (fun eq => hij (congrArg fe eq))
      (AssemblyFaces.separated_flags x src hfwd.1 M route e hfwd.2.1 f g hf hg hs) hx1

#print axioms dispatch_physical_pairs
end
end ConvexUnfolding.SectionK.FacePairs
