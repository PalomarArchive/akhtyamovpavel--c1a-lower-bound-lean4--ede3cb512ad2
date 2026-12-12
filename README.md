# Lower Bound $C_{1a} \ge 143/100$ for Tao's Autocorrelation Constant 1a

Standalone Mathlib-only Lean 4 formalization of the unconditional lower bound

$$C_{1a} \ge \frac{143}{100} = 1.43$$

for Terence Tao's [Optimization Constant 1a](https://teorth.github.io/optimizationproblems/constants/1a.html) (the Sidon-set autocorrelation constant), improving on $1.2748$ (Matolcsi–Vinuesa 2010), $1.2802$ (Ivanisvili–Xie 2026), $1.292$ (Piterbarg–Bajaj–Vincent 2026), the author's prior Lean 4 bounds $13/10 = 1.30$ ([PALOMAR-2026-11-27-000088 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000088&version=1)), $131/100$ ([v2](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000088&version=2)), $13115/10000$, $135/100$, $137/100$, $138/100$ ([v3](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000088&version=3)), and $140/100 = 1.40$, as well as the unformalized $1.36028952297$ bound (`[Asm2026]`).

## Formal Statement

The trusted statement surface in [`Challenge.lean`](Challenge.lean) imports only canonical `Mathlib` and reproduces verbatim the $L^2$ definition of `Constant1a.C1a` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/OptimizationConstants/1a.lean) (commit `9097e2f90e66`):

```lean
noncomputable def C1a : ℝ :=
  sSup {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
    C * (∫ x in (- 1 / 4)..(1 / 4), f x) ^ 2
      ≤ sSup {∫ x, f (t - x) * f x | t ∈ Icc (- 1 / 2 : ℝ) (1 / 2)}}

theorem c1a_ge_143_div_100 : (143 / 100 : ℝ) ≤ C1a
```

## Proof Architecture

The proof in [`C1aLowerBound/A1/Cert1430/Main.lean`](C1aLowerBound/A1/Cert1430/Main.lean) proves `C1aLower.A1.Cert1430.c1a_ge_143_div_100` via the `M345 V4` Fourier-moment Fejér–Riesz semidefinite relaxation, 15 distinct certified Fourier-moment endpoint inequalities (applied 101 times with integer weights across the 47 leaf closures), and a 47-leaf 11D sine-moment binary branch-and-bound certificate:

1. **Analytic reduction, Fourier-moment inequalities & endpoint library (`C1aLowerBound/A1/NormBound.lean`, `Reduction.lean`, `SineSDPMath.lean`, `TwoGridMath.lean`, `TwoGridCov.lean`, `M345EndpointCore.lean`, `M345EndpointData.lean`, `M345Endpoint.lean`):** handles the zero-mass case directly (`C1a_ge_of_normalized_bound`), normalizes positive-mass nonnegative $L^2$ functions to a unit-mass density $h$ on $[-1/4, 1/4]$ with $\int h = 1$ and an upper bound $\Omega$ on the normalized autoconvolution (discharging $\Omega > 2$ immediately since $2 > 143/100$, so the remaining refutation case $\Omega \le 143/100$ lies in $[1, 2]$), defines cosine/sine Fourier moments $a_k, b_k$ ($1 \le k \le 144$, $b_1 \ge 0$ by reflection), certifies 15 distinct endpoint Fourier-moment inequalities (`epSpec0`..`epSpec14` in `M345EndpointData.lean`, checked via `checkEndpointSpec` by `decide +kernel`, where `M345EndpointCore.lean` and `M345Endpoint.lean` combine integer polynomial certificates for pointwise trigonometric minorants with continuous integral estimates `endpoint_integral_sq_le` / `checkEndpointSpec_integral_sound` and accumulate 101 weighted applications into the 47 leaf certificates via `runEndpoints_sound`), and establishes unweighted and weighted Parseval inequalities, base, box-weighted, and matrix Hermitian Toeplitz Fejér–Riesz PSD certificates ($T_f \succeq 0$, $T_\nu \succeq 0$, $200(\Omega - T_g) \succeq 0$), coupled moment matrices ($C_{ab} - M_{ab}$, $M_{\text{master}}$, Schur/Parseval matrix blocks), and 3D SOCP cones.
2. **Pure-`Int`/`Nat` 10-level 4-way trie + `QTrie2` + `B96` Kronecker-SWAR + 16-bucket zero-`Trie.add` stream verifier (`12` core verifier modules `M345Core`..`M345Bridge`, plus the `3` endpoint modules above = `15` `M345*` modules total):** packs all lossless integer factors into 144×40-bit `Nat` chunks (`M345Pack`), shifts $\nu$-Toeplitz directly into $f$-Toeplitz (`shiftNuToF`) and coalesces all Toeplitz lags in a 2-channel `QTrie2`, evaluates autocorrelations, cross-correlations, and Gram products via `B96 = 2^96` Kronecker-substitution `Nat.mul` into a 10-level 4-way `Trie` (base-31 `deg4` keys), and closes sharded leaves via 16-bucket DFS-ordered `BucketsAcc` streams (`checkPartEqB` / `checkPartCloseL1B`) with zero Mathlib imports in certificate shards and complete soundness proofs (`0 sorry`).
3. **47-leaf `1.43` certificate (`C1aLowerBound/A1/Cert1430/`):**
   - `Leaf001..Leaf047` (`321` zero-Mathlib shards in 3 balanced build lanes, `66 MB`) + `Main.lean` (`46` exact binary split nodes on $(b_1,\dots,b_{11})$): closes the entire domain in **47 leaves** via pure $L^1$ cancellation (`checkPartCloseL1B`), with zero OBBT, zero 2D Toeplitz, and zero matrix completion.

The proof uses zero `sorry` outside `Challenge.lean` and only Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Repository Layout

- `Challenge.lean` — Mathlib-only statement surface (`Constant1a.C1a`, `Constant1a.c1a_ge_143_div_100`).
- `Solution.lean` — exports the proved theorem `Constant1a.c1a_ge_143_div_100`.
- `C1aLowerBound/Defs.lean` — shared definition of `Constant1a.C1a` (identical to `Challenge.lean`).
- `C1aLowerBound/A1/` — Normalized-density reduction, `M345EndpointData`, `M345*` verifier & soundness stack, and sharded `Cert1430` proof (`321` zero-Mathlib leaf shards across 3 lanes, `Main.lean`).
- `C1aLowerBound.lean` — library root importing `Defs` and `A1.Cert1430.Main`.
- `comparator.json`, `formalization.yaml`, `.github/workflows/palomar-preflight.yml` — Palomar Registry configuration and mechanical preflight workflow.

## License

Apache License, Version 2.0. See [`LICENSE`](LICENSE).
