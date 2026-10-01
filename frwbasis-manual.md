# `frwbasis.m` — manual

## Distribution bundle

This chain package requires [NumPolyLog](https://github.com/munuxi/Multiple-Polylogarithm),
which should be installed separately. This repository includes `symbology.m`,
`frwloop.m`, `frwloop-manual.md`, and `frw-manual.nb`. Load NumPolyLog first,
followed by `symbology.m`, `frwbasis.m`, and `frwloop.m`. `frwbasis.m` supplies the shared chain contour/cocycle machinery;
`frwloop.m` supplies its one-loop n-gon counterpart.

Companion to the FRW coaction draft and the Lam (arXiv:2412.06705) coefficient
derivation. Chains only. Load with `Get["…/code/frwbasis.m"]`, using the absolute
path.

### Conventions
- **Decorated graph** `g`: a list of `n-1` edge decorations from
  `"="` pinched, `">"` oriented right, `"<"` oriented left, `"."` broken.
  Vertices are `1..n`; edge `i` joins sites `i,i+1`.
- **Kinematics**: `x[i]` energies, `EX[i]`=X_i, `EY[i]`=Y_{i,i+1}.
- **Twist exponents**: `al[i]`=α_i; `alS[S]`=Σ over a vertex set.
- A **tube** `{i,j}` is the vertex interval `i..j`; its polynomial is `TubePoly[{i,j},n]`.

---

## 1. Graphs, tubes, tubings

| Function | Returns |
|---|---|
| `aDec[n]` | all 4^(n-1) decorated graphs |
| `AllTubes[n]` | all tubes (intervals) `{i,j}` |
| `TubePoly[{i,j},n]` | tube polynomial B_τ = Σ(x+X) + boundary Y's |
| `CutTubings[g]` | the **set** 𝖢_g of cut tubings (Box "acyclicToTubings"); a list of tubings, each a list of tubes. Degenerate graphs have |𝖢_g|>1 |
| `Regions[g]` | regions R_g: maximal runs of pinched-edge–joined vertices |
| `RegionLetters[g]` | the cut letters f_r, as `region -> f_r` |
| `SgnTubing[csf,g]` | sgn_𝖼 (eq. "sgn") for a tubing |

```mathematica
aDec[2]                  (* {{=},{>},{<},{.}} *)
CutTubings[{"<",">"}]    (* 2 tubings — degenerate *)
RegionLetters[{"<",">"}] (* {{1}->X1-Y12, {2}->X2+Y12+Y23, {3}->X3-Y23} *)
```

---

## 2. The two bases

| Function | Returns |
|---|---|
| `GammaCycle[g]` | full cycle-basis record for γ_g = δ_{𝖢_g}(Δ_g): tubings, signs, degeneracy flag, regions, letters, the abstract `cycle` |
| `PhiForm[g]` | integrand-basis form φ_g = Ω[Γ̌_g] as a dlog wedge |
| `ContourBasis[n]` | association `g -> GammaCycle[g]` |
| `IntegrandBasis[n]` | association `g -> PhiForm[g]` |
| `ContourSummary[g]` | human-readable residues + chamber Δ_g |
| `FormRational[g]` | rational coefficient R with φ_g = R · dx_1∧…∧dx_n |

```mathematica
ContourSummary[{">"}]      (* +Res on {B12,B1}, chamber x1=-(X1+Y), x2=-(X2-Y) *)
FormRational[{"."}]        (* 1/(B1 B2) *)
```

---

## 3. Physical-contour coefficients (Lam)

| Function | Returns |
|---|---|
| `WW[a]`, `WWb[a]` | winding weights W(a), W̄(a); W−W̄=2πi |
| `PhysCoeffRule[g]` | coefficient c_g of γ_g in γ_phys: nested-tail base case plus the one-edge soft recursion (the active all-n rule) |
| `PhysCoeffClosed[g]` | the same coefficient as an explicit ternary sum over the left arrows |
| `PhysContourExpand[n]` | γ_phys = Σ_g c_g `gamma[g]` (abstract) |

```mathematica
PhysCoeffRule[{">",">"}]   (* W(α123) W̄(α23) W̄(α3) *)
PhysContourExpand[2]       (* reproduces draft eq. (2.72) *)
```

---

## 4. Physical-integrand decomposition

| Function | Returns |
|---|---|
| `PhysIntegrandExpand[n]` | φ_phys = Σ_g (−1)^{#broken} `phi[g]` over no-pinch graphs (draft eq. (2.85)); coefficients ±1, all n |

```mathematica
PhysIntegrandExpand[2]     (* phi[{<}] + phi[{>}] - phi[{.}] *)
```

---

## 5. The period map ⟨γ_g | φ_h⟩

The contour takes residues on its cut tubes (one variable eliminated per region via
Σ_{v∈r} x_v = −f_r), then integrates the chamber Δ_g = ∏_r Δ_r.

| Function | Returns |
|---|---|
| `PeriodData[g,h]` | full record: `ndim` (= n−|R_g|), free/eliminated vars, `formCut`=Res_{𝖢_g}[φ_h], `integrand`, `domain`, `vanishes` |
| `PeriodIntegral[g,h]` | `P[g,h] == Inactive[Integrate][…]` (single integral; a localized value when ndim=0) |
| `PeriodForm[g,h]` | just the unintegrated integral (RHS); `0` when the period vanishes |
| `PeriodProduct[g,h]` | factorized: prefactor × ∏_r (region integral) |
| `PeriodFactorize[g,h]` | the prefactor / per-region pieces / coupling, with a `factorizes` flag |
| `SeqResidue[R,tubes,n]` | (internal) sequential residue handling non-poles and degenerate 0/0 |

```mathematica
PeriodIntegral[{"="},{"="}]                  (* a single 1-dim Inactive integral *)
PeriodProduct[{"=",".","="},{"=",".","="}]   (* product of two region integrals *)
PeriodData[g,h]["vanishes"]                  (* support of the period matrix *)
```

---

## 6. Combining into the wavefunction

| Function | Returns |
|---|---|
| `CombineToIntegral[expr]` | replaces every `gamma[g] phi[h]` in `expr` by ⟨γ_g\|φ_h⟩ (unintegrated) |
| `PhysWavefunctionExpand[n]` | ψ = ⟨γ_phys\|φ_phys⟩ = Σ_{g,h} c_g d_h ⟨γ_g\|φ_h⟩, as a sum of `Inactive` integrals |

```mathematica
PhysWavefunctionExpand[3]   (* 25 unintegrated period integrals, each with its c_g d_h *)
```

Everything stays `Inactive` — wrap in `Activate` to evaluate.

---

## 7. CloseChainSymbol1less representation

For each region r={i..j}, `RegionChain[g,r]` builds the alternating energy chain
`{X_i, Y_{i,i+1}, …, X_j}` (endpoint X's shifted by boundary Y's so the chain energy = f_r).

| Function | Returns |
|---|---|
| `RegionChain[g,r]` | the chain (in EX/EY) of region r of g |
| `ContourChainInt[g]` | shuffle product `ShuffleProduct[CloseChain[chain_r] …]`, one per region, no weight argument / no prefactor |
| `ContourChainInt[g,w]` | weight-graded: Σ over {w_i≥0} with Σ_i(w_i−1)+n=w (n=#vertices) of (∏_r `al[region_r]`^{w_r}) · `ShuffleProduct[CloseChain[chain_r,w_r] …]` |
| `ShuffleProduct[…]` / `CiTiShuffle[…]` | shuffle product of symbols (polylogtool: S(fg)=S(f)⧢S(g)); inert while args contain `CloseChain`, fires once they become `CiTi[…]` words. `ShuffleProduct` is the head used in `ContourChainInt` and delegates to `CiTiShuffle` |
| `PeriodChainProduct[g,h]` | like `PeriodProduct` but region integrals rendered as `CloseChainSymbol1less` |
| `toXYsub` | rewrite `EX[i]→Subscript[X,i]`, `EY[i]→Subscript[Y,i,i+1]` |

Notes: the per-region symbols are combined by the **shuffle** product (not ordinary `Times`),
matching the polylogtool symbol convention; `CiTiShuffle` stays inert until the
`CloseChain[chain,w]` factors become `CiTi` tensors. The weight prefactor uses the
**multi-index** `al[v1,v2,…]` for each region (not `α_{v1}+α_{v2}+…`); note `al[i]` is the
single-vertex exponent and `al[v1,v2,…]` the region's combined one. The weight
constraint is `Σ_i(w_i−1)+n = w` with each `w_i ≥ 0`.

```mathematica
ContourChainInt[{"=",".","="}, 4]   (* weight splits (2,0),(1,1),(0,2) with al[..] prefactors *)
```

---

## 8. Physical FRW integral

| Function | Returns |
|---|---|
| `PhysTwist[n]` | u_G = ∏ x_v^{α_v} |
| `PhysDenominator[n]` | ∏ over all tubes B_τ |
| `PhysWavefunction[n]` | partial-fractioned wavefunction (eq. (2.85)): `Σ_g (-1)^#broken φ_g` over the 3^{n-1} no-pinch graphs — the expanded, ±1-numerator form |
| `PhysWavefunctionMaxTubings[n]` | the **same** rational, compact: `Σ_T (∏_e 2y_e)/∏_{τ∈T} B_τ` over the maximal tubings (Catalan(n−1) terms: 1,2,5,14,…; **two** at n=3, ABP 2.44) — Y's in the numerator |
| `MaxTubings[n]` | the maximal tubings = binary bracketings of (1…n); Catalan(n−1) of them, each a list of `2n−1` tubes (singletons + nests + full) |
| `PhysTubingTerm[T,n]` | one tubing term `(∏_e 2y_e)/∏_{τ∈T} B_τ` |
| `PhysIntegrand[n]` | u_G · `PhysWavefunction[n]` (partial-fractioned, with twist) |
| `PhysIntegrandMaxTubings[n]` | u_G · `PhysWavefunctionMaxTubings[n]` (compact, with twist) |
| `PhysForm[n]` | u_G · wavefunction · dx_1∧…∧dx_n |
| `PhysRegion[n]` | positive-orthant iterators `{{x[i],0,∞},…}` |
| `PhysIntegral[n]` | the whole thing as `Inactive[Integrate]` |
| `PhysIntegralN[n,rules,opts]` | numeric value via `NIntegrate` |

Both wavefunctions are the same rational `∏_e(2y_e)·ψ_G` (ψ_G = stripped cosmological-
polytope canonical form, ABP 1709.02813): `PhysWavefunction` is the expanded eq.-(2.85)
partial fraction (3^{n-1} ±1 terms), `PhysWavefunctionMaxTubings` the compact ABP-(2.44)
sum over binary bracketings (Catalan(n−1) terms with Y-numerators — the "two maximal
tubings" at n=3). Verified equal at n=2,3,4.

```mathematica
PhysIntegral[3]
PhysIntegralN[2, {al[1]->3/10, al[2]->2/5, EX[1]->2, EX[2]->3, EY[1]->1}]
```

---

## 9. Self-tests

`FRWBasisTests[]` reruns all validation checks (2-site = eq. (2.72), tubing signs,
degenerate-graph examples).

---

## Coefficients and proof status

`PhysCoeffRule` is the active coefficient formula.  It removes the old
per-tubing ambiguity: degenerate contours are already the signed zonotope
cycles `γ_g = δ_{𝖢_g}(Δ_g)`, so their coefficients need no `|𝖢_g|` correction.
The remaining research task is a direct all-n proof from Lam's fully twisted
pairing and relative limit; see `notes/zonotope-coefficients.md`.
