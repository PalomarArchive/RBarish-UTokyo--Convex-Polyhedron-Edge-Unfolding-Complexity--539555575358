module
public import ConvexUnfolding.Nets.Fibers.ScoreRoot

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Root score with an absent baseline vertex

When the baseline is outside the descendant set its entire score term vanishes.
A positive integer load at either active root then gives the strict rejection
margin by the same scanned source and moment estimates.
-/
@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.SRoot

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionC
open HistoryPlan KeyedInterpreter SourceReferenceGradients SourceFanGeometry
  SourceCurvatureCycle SourceConstructor SourceFinitePrecision SourcePlacement SourcePlacementInputs
  CircuitProgram FixedAssociation SourceMassBounds SourceMomentBounds SourceCurvatureMargin
  SourceTargets SourceTargetBounds SourcePrecisionBudget CircuitBounds DyadicBounds
open ConvexUnfolding.SectionD ConvexUnfolding.SectionD.SourceOverlay ConvexUnfolding.SectionD.SourceReferenceSplice
open ConvexUnfolding.SectionI.Fib.Loads (selSum selMoment)

theorem hqx_root01_without_baseline (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (o : ConvexUnfolding.SectionD.BinarySourceAssembly.Output) (href : Con.reference H x = some o)
    (env : List Node) (hrun : run [] MacroCircuitData.program = some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief) = some last)
    (hN : 0 < weights.length) (hT : 0 < T) (hw : ∀ w, w ∈ weights → 0 < w)
    (hs : weights.sum = 3*T) (ks : List Rat)
    (hk : ActualSourceCurvatures.curvatureList
      (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length = some ks)
    (c : Nat) (hc : c = 0 ∨ c = 1)
    (sel : List Bool) (hsel : sel.length = weights.length)
    (hload : 1 ≤ SATWeights.choose weights sel)
    (y : Nat) (hcand : y ∈ G4.candidates c) (S : List Nat) (hSn : S.Nodup)
    (hshape : ∀ z ∈ S, z = c ∨ MC.Src weights.length z ∨ z = L43.baseOf c ∨ G4.isHelper (G4.guardOf c) z = true)
    (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat) (nb : Nat → List Nat)
    (hpos : ∀ v, v < 285 → pos v = Ext.refP o v)
    (hposS : ∀ i, i < weights.length → pos (285 + i) = (1/2, literalSourceY weights.length T L i))
    (hhelp : ∀ z ∈ S, G4.isHelper (G4.guardOf c) z = true → 0 ≤ kap pos u lf z (nb z))
    (hkp : ∀ i, i < weights.length → 285 + i ∈ S → kap pos u lf (285 + i) (nb (285 + i)) = ks.getD i 0)
    (hown : ∀ i, i < weights.length → sel.getD i false = true → 285 + i ∈ S)
    (hbase : L43.baseOf c ∉ S) :
    qS pos u lf nb S (sub (pos y) (pos c)) (pos c) < -((nu/(T:Rat))/64) := by
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  have hpt : ∀ v, v < 285 → pos v = G4.pt v := fun v hv => (hpos v hv).trans (RG4.refP_pt H x src hx o href v hv)
  have hyl : y < 285 := RG4.helper_lt c hc3 y (List.mem_filter.mp (by unfold G4.candidates at hcand; exact hcand)).2
  have hcl : c < 285 := by omega
  obtain ⟨hg1, _, hg3, hg4⟩ := G4.g4_spec c hc3 y hcand
  simp only [dotG, subG] at hg1 hg3 hg4
  have hmu : G4.mu c = 1/32 := by
    unfold G4.mu; split
    · exfalso; omega
    · rfl
  rw [hmu] at hg1
  rw [← hpt y hyl, ← hpt c hcl] at hg1 hg3 hg4
  generalize he : sub (pos y) (pos c) = e at hg1 hg3 hg4 ⊢
  generalize hD : dot e (sub G4.O (pos c)) = eD at hg1
  have heD0 : 0 < eD := by grind
  -- the baseline bound `B`
  have hBnn : 0 ≤ ConvexUnfolding.SectionI.ReliefSelection.nu *
      (0 : Rat) + ConvexUnfolding.SectionI.ReliefSelection.eta T := by
    rw [nu_RS, eta_eq]
    have hn : 0 < nu := by unfold nu; decide +kernel
    have hw0 : 0 < nu/(T:Rat) := Scores.div_pos' hn (Rat.natCast_pos.mpr hT)
    rw [Rat.mul_zero,Rat.zero_add]
    exact Rat.le_of_lt (Scores.div_pos' hw0 (by decide))
  have hss := SS.score_split H x src hx o href weights.length c y hc3 S hSn hshape hcand pos u lf nb hpos hhelp
    ((ConvexUnfolding.SectionI.ReliefSelection.nu * (0 : Rat) +
      ConvexUnfolding.SectionI.ReliefSelection.eta T) * eD)
    (Rat.mul_nonneg hBnn (Rat.le_of_lt heD0)) (fun hb => False.elim (hbase hb))
  rw [he] at hss
  -- the source part
  have hlen := (SSrc.curvatureList_get _ _ weights.length 285 ks hk).1
  obtain ⟨hmarg, _⟩ := ActualSourceCurvatures.actual_scanned_curvature_margin env hrun T L weights relief
    last hkey hN hT hw hs ks hk
  have hhalf : 0 < halfMass T := by
    unfold halfMass
    exact Scores.div_pos' (by unfold nu; decide +kernel) (by have := Rat.natCast_pos.mpr hT; grind)
  have hk0 : ∀ i, i < weights.length → 0 ≤ ks.getD i 0 := by
    intro i hi
    have hm : ks.getD i 0 ∈ ks := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp
    have := hmarg _ hm; exact Rat.le_of_lt (by grind)
  have hsp := SSrc.source_part weights.length S hSn pos (fun z => kap pos u lf z (nb z)) sel
    (sourceHeights T L weights (initialBits T weights.length L)) ks hsel (sourceHeights_length _ _ _ _) hlen e (pos c)
    (by rw [hD]; grind) hg3 hg4
    (fun i hi => by rw [hposS i hi, SSrc.sample_y T L weights _ i hi])
    (fun i hi => by rw [SSrc.sample_y T L weights _ i hi]; exact (src_y_bounds _ T L i hN hT (by omega)).1)
    (fun i hi => by
      rw [SSrc.sample_y T L weights _ i hi]
      have := (src_y_bounds _ T L i hN hT (by omega)).2; grind)
    hkp hk0 hown
  rw [hD] at hsp
  -- Lemma 4.4 with the Lean reference
  have hq := Loads.lemma44_root_lean env hrun T L weights relief last hkey hN hT hw hs ks hk sel
    0 (by simpa using hload) eD e.2
    (qS pos u lf nb S e (pos c)) (by grind) (by grind) (by grind) (by
      rw [nu_RS, eta_eq] at hss
      unfold qS at hss ⊢
      grind)
  exact hq


#print axioms hqx_root01_without_baseline
end ConvexUnfolding.SectionI.Fib.SRoot
