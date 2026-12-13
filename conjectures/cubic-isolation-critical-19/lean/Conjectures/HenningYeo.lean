import Conjectures.TotalDomination
import Conjectures.LamWeiP2
import Conjectures.LamWeiMain
import Conjectures.HenningYeoCore

/-!
# Henning–Yeo Theorem 2 and Lam–Wei Theorem 1 (Zero-Axiom Assembly)

Assembles the zero-axiom proofs of:
- `lam_wei_total_domination` (Lam & Wei, *Utilitas Math.* 72 (2007), Theorem 1):
  any finite simple graph with `δ ≥ 2` and no `P₃` of degree-2 vertices satisfies
  `2 * γ_t(G) ≤ |V(G)|`.
- `henning_yeo_reduced` (Henning & Yeo, *Electron. J. Combin.* 14 (2007), #R65, Theorem 2):
  any connected reduced graph with `δ ≥ 2` and `Δ ≥ 3` satisfies
  `2 * γ_t(G) ≤ |V(G)| + hyChargedCount G`.
- `henning_yeo_atMostOne_ge4` (unified specialization covering every application in
  `paper.tex`): any connected graph with `δ ≥ 2`, `Δ ≥ 3`, and at most one
  connected component of `lowSubgraph G` of order `≥ 4` satisfies
  `2 * γ_t(G) ≤ |V(G)| + hyChargedCount G`.
- `henning_yeo_all_zero`: unconditional bound `2 * γ_t(G) ≤ |V(G)| + hyChargedCountAllZero G`.
-/

set_option autoImplicit false

/-- Lam & Wei (2007), Theorem 1: every finite simple graph with minimum degree at least 2
and no path of three degree-2 vertices satisfies `2 * γ_t(G) ≤ |V(G)|`. -/
theorem lam_wei_total_domination
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hnoP3 : ∀ v : V, G.degree v = 2 →
      ∀ u w : V, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) :
    2 * totalDominationNumber G ≤ Fintype.card V :=
  lam_wei_of_lemma6
    (fun _ G _ hmin' hnoP3' hnorem hp2 => lam_wei_lemma6 G hmin' hnoP3' hnorem hp2)
    G hmin hnoP3

/-- Henning & Yeo (2007), Theorem 2 for reduced graphs. -/
theorem henning_yeo_reduced
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hmax : ∃ v : V, 3 ≤ G.degree v)
    (hred : IsReducedLow G) :
    2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCount G :=
  henning_yeo_reduced_of_lam_wei
    (fun n G _ hmin' hnoP3' => by
      simpa only [Fintype.card_fin] using lam_wei_total_domination G hmin' hnoP3')
    G hconn hmin hmax hred

/-- Henning & Yeo (2007), Theorem 2 for connected graphs with `δ ≥ 2`, `Δ ≥ 3`, and at most
one low component of order `≥ 4`. -/
theorem henning_yeo_atMostOne_ge4
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected)
    (hmin : ∀ v : V, 2 ≤ H.degree v)
    (hmax : ∃ v : V, 3 ≤ H.degree v)
    (hatMostOne : ∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
      4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) :
    2 * totalDominationNumber H ≤ Fintype.card V + hyChargedCount H :=
  henning_yeo_atMostOne_ge4_of_lam_wei
    (fun n G _ hmin' hnoP3' => by
      simpa only [Fintype.card_fin] using lam_wei_total_domination G hmin' hnoP3')
    H hconn hmin hmax hatMostOne

/-- Unconditional Henning–Yeo bound charging all `|C| ≡ 0 (mod 4)` low components. -/
theorem henning_yeo_all_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hmax : ∃ v : V, 3 ≤ G.degree v) :
    2 * totalDominationNumber G ≤ Fintype.card V + hyChargedCountAllZero G :=
  henning_yeo_all_zero_of_lam_wei
    (fun n G _ hmin' hnoP3' => by
      simpa only [Fintype.card_fin] using lam_wei_total_domination G hmin' hnoP3')
    G hconn hmin hmax
