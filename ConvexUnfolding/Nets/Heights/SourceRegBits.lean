module

public import ConvexUnfolding.Nets.Heights.SourceFacets
public import ConvexUnfolding.Nets.Body.RegisterBounds

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `RegBitsSource`: register bits of the source fan at `u = 4^-k`

Module `ConvexUnfolding.Nets.Heights.SourceRegBits`,
namespace `ConvexUnfolding.SectionI.SizeBounds`.

A second linear abstract interpretation, `valLin`, bounds the binary height of the *value* of a
circuit at any parameter `u` with `Height M u`, provided every constant leaf has height `≤ M`
(`valLin_sound`): constants and the parameter count `M`, `+` adds the two heights plus one, `·` adds
them, `-` and `1/` keep them (`1/0 = 0` in `Rat`). Like `absLA`, `valLin` depends only on the shape of
the circuit (`valLin_erase`), so it is evaluated once for each of the six source-facet shapes
(`shapeV_*`, closed `decide`s on the zero-gradient instances): every subcircuit `t` of every
certificate circuit of every source-fan facet has `(valLin t).ev M ≤ 538·M + 142`.

With the leaf height `B = 4G+1` of `SourceFacets.source_setup` (`G ≤ 1003436·n² + 14382`,
`n = |x| + H x`) and `u = squeezeOf k · squeezeOf k` (`Height (2k) u`), `M = 4G+1+2k` gives

**Proved (no hypotheses):**
`source_reg_bits : Con.RegBitsSource 2159394272 30950745`,
i.e. every subexpression `e'` of every circuit of `Con.facetExprs g` (12 coordinates and the physical
area) of every facet `g` of the actual source fan of `reference H x` satisfies
`ratBits (value (4^-k) e') ≤ 2159394272·(k + n²) + 30950745`, for every `k`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.SizeBounds

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.DividedDifference ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionC.LiteralBodyCertificate ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.SourcePlaneLiteral ConvexUnfolding.SectionC.SourceRootAdapter
open ConvexUnfolding.SectionC.SourceRootedFan ConvexUnfolding.SectionC.SourceFanGeometry
open ConvexUnfolding.SectionC.SourceCoefficientHeights (height_power_two)
open ConvexUnfolding.SectionC.SourceFinitePrecision ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionB.FiniteSchedule (compressionBits reliefExponent)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-! ## Value heights at an arbitrary parameter -/

/-- Height of the value of a circuit at `u`, as a linear form in a common bound `M` for the leaves and `u`. -/
def valLin : Expr → Lin
  | .const _ => ⟨1,0⟩
  | .param => ⟨1,0⟩
  | .neg a => valLin a
  | .add a b => ((valLin a).sum (valLin b)).shift 1
  | .mul a b => (valLin a).sum (valLin b)
  | .inv a => valLin a

/-- **Soundness of `valLin`.** -/
theorem valLin_sound (M : Nat) (u : Rat) (hu : Height M u) : ∀ e : Expr, Leaves M e →
    Height ((valLin e).ev M) (PointwiseEvaluation.value u e)
  | .const q, hl => by
    show Height (1*M+0) q
    rw [Nat.one_mul,Nat.add_zero]; exact hl
  | .param, _ => by
    show Height (1*M+0) u
    rw [Nat.one_mul,Nat.add_zero]; exact hu
  | .neg e, hl => by
    show Height _ (-PointwiseEvaluation.value u e)
    exact height_neg (valLin_sound M u hu e hl)
  | .add e f, hl => by
    show Height ((((valLin e).sum (valLin f)).shift 1).ev M)
      (PointwiseEvaluation.value u e+PointwiseEvaluation.value u f)
    rw [ev_shift,ev_sum]; exact height_add (valLin_sound M u hu e hl.1) (valLin_sound M u hu f hl.2)
  | .mul e f, hl => by
    show Height (((valLin e).sum (valLin f)).ev M)
      (PointwiseEvaluation.value u e*PointwiseEvaluation.value u f)
    rw [ev_sum]; exact height_mul (valLin_sound M u hu e hl.1) (valLin_sound M u hu f hl.2)
  | .inv e, hl => by
    show Height ((valLin e).ev M) (1/PointwiseEvaluation.value u e)
    rw [Rat.div_def,Rat.one_mul]; exact height_inv (valLin_sound M u hu e hl)

/-- One linear form for every subcircuit of `e`. -/
def valAll (e : Expr) : Lin := joinAll ((subs e).map valLin)

/-- One linear form for every subcircuit of every certificate circuit of a facet. -/
def valReg (f : EFacet) : Lin := joinAll ((certExprs f).map valAll)

theorem valLin_erase : ∀ e : Expr, valLin (erase e)=valLin e
  | .const _ => rfl
  | .param => rfl
  | .neg a => valLin_erase a
  | .add a b => by
    show ((valLin (erase a)).sum (valLin (erase b))).shift 1=_; rw [valLin_erase a,valLin_erase b]; rfl
  | .mul a b => by show (valLin (erase a)).sum (valLin (erase b))=_; rw [valLin_erase a,valLin_erase b]; rfl
  | .inv a => valLin_erase a

theorem valAll_erase (e : Expr) : valAll (erase e)=valAll e := by
  show joinAll ((subs (erase e)).map valLin)=joinAll ((subs e).map valLin)
  rw [subs_erase,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  exact valLin_erase t

/-- `valReg` through erased certificate circuits. -/
theorem valReg_erase (f : EFacet) : valReg f=joinAll (((certExprs f).map erase).map valAll) := by
  show joinAll ((certExprs f).map valAll)=_
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  exact (valAll_erase e).symm

/-- `AllSub` from membership in `subs`. -/
theorem allSub_of_subs (P : Expr → Prop) : ∀ e : Expr, (∀ t, t∈subs e → P t) → Con.Expr.AllSub P e
  | .const _, h => h _ List.mem_cons_self
  | .param, h => h _ List.mem_cons_self
  | .neg a, h => ⟨h _ List.mem_cons_self,allSub_of_subs P a (fun t ht => h t (List.mem_cons_of_mem _ ht))⟩
  | .add a b, h => ⟨h _ List.mem_cons_self,
      allSub_of_subs P a (fun t ht => h t (List.mem_cons_of_mem _ (List.mem_append_left _ ht))),
      allSub_of_subs P b (fun t ht => h t (List.mem_cons_of_mem _ (List.mem_append_right _ ht)))⟩
  | .mul a b, h => ⟨h _ List.mem_cons_self,
      allSub_of_subs P a (fun t ht => h t (List.mem_cons_of_mem _ (List.mem_append_left _ ht))),
      allSub_of_subs P b (fun t ht => h t (List.mem_cons_of_mem _ (List.mem_append_right _ ht)))⟩
  | .inv a, h => ⟨h _ List.mem_cons_self,allSub_of_subs P a (fun t ht => h t (List.mem_cons_of_mem _ ht))⟩

theorem facetExprs_eq (f : EFacet) : Con.facetExprs f=certExprs f := rfl

/-! ## The six shapes -/

/-- The value-height bound of one facet. -/
def ShapeV (f : EFacet) : Prop := (valReg f).a≤538 ∧ (valReg f).b≤142

/-- The previous corner of a fan step (shape only). -/
def PrevS (p : E3) : Prop := p=literalRoot2 ∨ ∃ a b c d, p=sourcePoint a b c d

set_option maxRecDepth 40000 in
theorem shapeV_left (p : E3) (hp : PrevS p) (a b c d : Rat) :
    ShapeV (rootedLeft literalRoot0 p (sourcePoint a b c d) (normal a b)) := by
  rcases hp with rfl|⟨e,f,a',b',rfl⟩
  · have e3 : valReg (rootedLeft literalRoot0 literalRoot2 (sourcePoint a b c d) (normal a b))=⟨212,60⟩ := by
      rw [valReg_erase,(show (certExprs (rootedLeft literalRoot0 literalRoot2 (sourcePoint a b c d) (normal a b))).map erase=(certExprs (rootedLeft literalRoot0 literalRoot2 (sourcePoint 0 0 0 0) (normal 0 0))).map erase from rfl),
        ←valReg_erase]; decide
    unfold ShapeV; rw [e3]; decide
  · have e3 : valReg (rootedLeft literalRoot0 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))=⟨538,142⟩ := by
      rw [valReg_erase,(show (certExprs (rootedLeft literalRoot0 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))).map erase=(certExprs (rootedLeft literalRoot0 (sourcePoint 0 0 0 0) (sourcePoint 0 0 0 0) (normal 0 0))).map erase from rfl),
        ←valReg_erase]; decide
    unfold ShapeV; rw [e3]; decide

set_option maxRecDepth 40000 in
theorem shapeV_right (p : E3) (hp : PrevS p) (a b c d : Rat) :
    ShapeV (rootedRight literalRoot1 p (sourcePoint a b c d) (normal a b)) := by
  rcases hp with rfl|⟨e,f,a',b',rfl⟩
  · have e3 : valReg (rootedRight literalRoot1 literalRoot2 (sourcePoint a b c d) (normal a b))=⟨212,60⟩ := by
      rw [valReg_erase,(show (certExprs (rootedRight literalRoot1 literalRoot2 (sourcePoint a b c d) (normal a b))).map erase=(certExprs (rootedRight literalRoot1 literalRoot2 (sourcePoint 0 0 0 0) (normal 0 0))).map erase from rfl),
        ←valReg_erase]; decide
    unfold ShapeV; rw [e3]; decide
  · have e3 : valReg (rootedRight literalRoot1 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))=⟨375,101⟩ := by
      rw [valReg_erase,(show (certExprs (rootedRight literalRoot1 (sourcePoint e f a' b') (sourcePoint a b c d) (normal a b))).map erase=(certExprs (rootedRight literalRoot1 (sourcePoint 0 0 0 0) (sourcePoint 0 0 0 0) (normal 0 0))).map erase from rfl),
        ←valReg_erase]; decide
    unfold ShapeV; rw [e3]; decide

set_option maxRecDepth 40000 in
theorem shapeV_base (p : E3) (hp : PrevS p) (a b : Rat) :
    ShapeV (rootedBase literalRoot0 literalRoot1 p (normal a b)) := by
  rcases hp with rfl|⟨e,f,a',b',rfl⟩
  · have e3 : valReg (rootedBase literalRoot0 literalRoot1 literalRoot2 (normal a b))=⟨49,19⟩ := by
      rw [valReg_erase,(show (certExprs (rootedBase literalRoot0 literalRoot1 literalRoot2 (normal a b))).map erase=(certExprs (rootedBase literalRoot0 literalRoot1 literalRoot2 (normal 0 0))).map erase from rfl),
        ←valReg_erase]; decide
    unfold ShapeV; rw [e3]; decide
  · have e3 : valReg (rootedBase literalRoot0 literalRoot1 (sourcePoint e f a' b') (normal a b))=⟨212,60⟩ := by
      rw [valReg_erase,(show (certExprs (rootedBase literalRoot0 literalRoot1 (sourcePoint e f a' b') (normal a b))).map erase=(certExprs (rootedBase literalRoot0 literalRoot1 (sourcePoint 0 0 0 0) (normal 0 0))).map erase from rfl),
        ←valReg_erase]; decide
    unfold ShapeV; rw [e3]; decide

/-- **Induction over the source cells** (value heights). -/
theorem rootedFan_val : ∀ (gs : List Gradient) (p : E3) (g : Gradient), PrevS p →
    ∀ f, f∈rootedFan literalRoot0 literalRoot1 p g gs → ShapeV f
  | [], p, g, hp, f, hf => by
    simp only [rootedFan,List.mem_singleton] at hf
    subst hf
    exact shapeV_base p hp g.1 g.2
  | h::hs, p, g, hp, f, hf => by
    simp only [rootedFan,List.mem_cons] at hf
    rcases hf with rfl|rfl|hf
    · exact shapeV_left p hp g.1 g.2 h.1 h.2
    · exact shapeV_right p hp g.1 g.2 h.1 h.2
    · exact rootedFan_val hs _ h (Or.inr ⟨g.1,g.2,h.1,h.2,rfl⟩) f hf

/-- Every facet of the actual source fan of `reference H x` has the value-height bound. -/
theorem source_fan_shapeV (x : W) (src : BinarySource.Source) (H : W → Nat) (hx : BinarySource.parse x=some src)
    (o : ConvexUnfolding.SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o) :
    ∀ g, g∈macroSourceFan o.environment o.compiled.target (compressionBits (H x)) o.compiled.weights
        (initialBits o.compiled.target o.compiled.weights.length (compressionBits (H x))) → ShapeV g := by
  have hr' : Interface.referenceOf Con.relief x (compressionBits (H x))
      (1/power (reliefExponent (H x)))=some o := hr
  obtain ⟨o',h1,_,_,_,hrun,_⟩ := Con.construct_spec x src hx (compressionBits (H x))
    (1/power (reliefExponent (H x)))
  have e : o'=o := Option.some.inj (h1.symm.trans hr')
  subst e
  intro g hg
  rw [macroSourceFan,(macro_root_shapes _ hrun).1,(macro_root_shapes _ hrun).2.1,
    (macro_root_shapes _ hrun).2.2.1] at hg
  exact rootedFan_val _ _ _ (Or.inl rfl) g hg

/-! ## `RegBitsSource` -/

theorem squeeze_sq_height (k : Nat) : Height (2*k) (Con.squeezeOf k*Con.squeezeOf k) := by
  have hs : Height k (Con.squeezeOf k) := by
    show Height k (1/power k)
    have := height_div height_one (height_power_two k)
    rwa [Nat.zero_add] at this
  have := height_mul hs hs
  rwa [show k+k=2*k by omega] at this

/-- **SB's register-level obligation `RegBitsSource`**: every register of every
source-fan facet circuit of `reference H x` has `ratBits` of its value at `u = 4^-k` at most
`2159394272·(k + n²) + 30950745`, `n = |x| + H x`. -/
theorem source_reg_bits : Con.RegBitsSource 2159394272 30950745 := by
  intro x src H hx o hr k g hg e he
  obtain ⟨G,_,_,hGle,hsh⟩ := source_setup x src H hx o hr
  have hl := (hsh g hg).1
  have hv := source_fan_shapeV x src H hx o hr g hg
  have hu := squeeze_sq_height k
  have he' : e∈certExprs g := by rw [←facetExprs_eq]; exact he
  refine allSub_of_subs _ e ?_
  intro t ht
  have hlt := leaves_subs _ e (leavesF_cert _ g hl e he') t ht
  have hM := valLin_sound (4*G+1+2*k) _ (height_mono hu (by omega)) t
    (leaves_mono _ _ (by omega) t hlt)
  have h1 : (valLin t).ev (4*G+1+2*k)≤(valAll e).ev (4*G+1+2*k) :=
    ev_le_joinAll _ _ _ (List.mem_map_of_mem (f := valLin) ht)
  have h2 : (valAll e).ev (4*G+1+2*k)≤(valReg g).ev (4*G+1+2*k) :=
    ev_le_joinAll _ _ _ (List.mem_map_of_mem (f := valAll) he')
  have h3 := lin_ev_le _ 538 142 (4*G+1+2*k) hv.1 hv.2
  have h4 := ratBits_le_height _ _ (height_mono hM (Nat.le_trans h1 (Nat.le_trans h2 h3)))
  show Con.ratBits _≤_
  rw [Nat.pow_two]
  omega

end ConvexUnfolding.SectionI.SizeBounds
