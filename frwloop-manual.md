# `frwloop.m` — manual

## Distribution bundle

Install [NumPolyLog](https://github.com/munuxi/Multiple-Polylogarithm) separately, then use these files as one runnable set:

1. `symbology.m`
2. `frwbasis.m`
3. `frwloop.m`
4. `frwbasis-manual.md`
5. `frwloop-manual.md`
6. `frw-manual.nb`

NumPolyLog and the first three listed files are required code, in that load order. The two
Markdown files are reference manuals. The notebook is the runnable, combined
chain/loop manual. The former `FRW_chain_example.nb` has been merged into
`frw-manual.nb`; its chain examples and numerical benchmarks are included there.

One-loop **n-gon** FRW graphs, the cyclic analogue of `frwbasis.m` (FRW chains). Same names
with a **`Loop`** suffix. `frwloop.m` uses `alS`, `WW`, and `WWb` from `frwbasis.m`; load:

```mathematica
Get["/absolute/path/0. package/NumPolyLog.m"];
Get["/absolute/path/0. package/symbology.m"];
Get["/absolute/path/0. package/frwbasis.m"];
Get["/absolute/path/0. package/frwloop.m"];
```

---

## 1. Conventions

The n-gon: vertices `1..n` on a cycle, edges `e_i = (i, i+1 mod n)`, so `e_n = (n,1)` closes
the loop. A **decorated graph** `g` is a length-`n` list, one decoration per edge:

| symbol | name | on `e_i = (i, i+1)` |
|---|---|---|
| `"="` | pinched / **double edge** | endpoints merge (a region) |
| `">"` | oriented | `i → i+1` |
| `"<"` | oriented | `(i+1) → i` |
| `"."` | broken | edge cut |

Kinematics: `x[v]` (integrated energy), `Subscript[X,v]=X_v` (external), `Subscript[Y,a,b]=Y_{a,b}`
(edge energy, labelled by its two sites; loop edge `Y_{n,1}`), `Subscript[α,v]=α_v` (twist).
A **tube** is a sorted vertex list (an arc, or the full graph `Range[n]`).

---

## 2. chain → loop dictionary

| chain (`frwbasis.m`) | loop (`frwloop.m`) | what |
|---|---|---|
| `aDec[n]` | `aDecLoop[n]` | decorated n-gons with **no inner cycle** after merging `"="` edges — the **basis index** (`>3^n−2`; `"="`=double edge) |
| `ContourBasis[n]` | `ContourBasisLoop[n]` | **cycle** basis `g -> GammaCycleLoop[g]` |
| `IntegrandBasis[n]` | `IntegrandBasisLoop[n]` | **cocycle** basis `g -> PhiFormLoop[g]` |
| `GammaCycle[g]` | `GammaCycleLoop[g]` | cycle `γ_g = δ_{C_g}(Δ_g)` (tubings, signs, regions, letters) |
| `PhiForm[g]` | `PhiFormLoop[g]` | cocycle `φ_g` (dlog top-form) |
| `FormRational[g]` | `FormRationalLoop[g]` | **the integrand of one graph** (all types, incl. `"="`) |
| `PhysIntegrandExpand[n]` | `PhysIntegrandExpandLoop[n]` | `Σ_g (−1)^#broken φ[g]` (`3^n−2` terms) |
| `PhysWavefunction[n]` | `PhysWavefunctionLoop[n]` | expansion `/. phi[g]->FormRationalLoop[g]` (`3^n−2` terms) |
| `PhysIntegrand[n]` | `PhysIntegrandLoop[n]` | `u_G · PhysWavefunctionLoop[n]` |
| `PhysWavefunctionMaxTubings[n]` | `PhysWavefunctionMaxTubingsLoop[n]` | **compact** form |
| `PhysIntegrandMaxTubings[n]` | `PhysIntegrandMaxTubingsLoop[n]` | `u_G ·` compact |
| `PhysTwist[n]` | `PhysTwistLoop[n]` | twist `∏_v x_v^{α_v}` |
| `PhysCoeffRule` | `PhysCoeffLoop[g]` | conjectural physical-contour coefficient of `gamma[g]` |
| `PhysContourExpand` | `PhysContourExpandLoop[n]` | `gamma_phys = Σ_g PhysCoeffLoop[g] gamma[g]` |
| `pinchGammaRatio` | `PinchGammaRatioLoop[g]` | regional Gamma normalization for pure periods |

Supporting (loop) functions: `LoopEdge`, `LoopTubes`, `LoopTubePoly`, `TubeAllowedQLoop`,
`CutTubingsLoop`, `RegionsLoop`, `RegionLettersLoop`, `TubeOrderLoop`, `SgnTubingLoop`,
`PhiFormListLoop`, `PhysDecLoop`, `LoopCounts`.

---

## 3. The two bases (cycles & cocycles)

Indexed by `aDecLoop[n]` — all decorated graphs **except** those with an inner cycle after the
`"="` edges are contracted (so `{"=",">"}` and the closed flows are dropped; e.g. `{"=",">"}`
collapses vertices 1,2 and the `>` becomes a self-loop). Still larger than the `3^n−2` physical
set (10 at `n=2`, 50 at `n=3`), since the `"="` double edges remain:

```mathematica
ContourBasisLoop[n]    (* g -> GammaCycleLoop[g] : tubings, signs, regions, letters, cycle *)
IntegrandBasisLoop[n]  (* g -> PhiFormLoop[g]    : dlog top-form cocycle *)
```

(`GammaCycleLoop`'s `"letters"` is `Indeterminate` on graphs where the loop cut-tubing tubes do
not span — the loop is degenerate where the chain is not.)

---

## 4. Physical-contour coefficient conjecture

`PhysCoeffLoop[g]` is the current conjectural coefficient `c_g` in

```mathematica
PhysContourExpandLoop[n]
(* gamma_phys = Sum_g PhysCoeffLoop[g] gamma[g] *)
```

It does **not** cut the closing edge. First merge the `"="` edges into the cyclic regions of
`g`. `PhysCoeffLoop` sums over every nonempty ordered layering of those regions for which each
`">"` edge points from an earlier to a later layer and each `"<"` edge points from a later to an
earlier layer. A `"."` edge is unrestricted. For each allowed layering, the first layer gives
`WW[alS[Range[n]]]`, every later layer gives `WWb` of that layer together with all later layers,
and regions on the same layer give a factor `2 Pi I`.

The coefficient is a conjecture supported by the bubble, triangle, and box checks; it is not an
all-`n` proof. `PinchGammaRatioLoop[g]` is separate from `PhysCoeffLoop[g]`: it multiplies the
pure close-chain period once for each cyclic region. The package provides the cycle basis,
coefficients, and physical loop integrand. It does not yet provide one packaged function that
evaluates an arbitrary loop-cycle period at a requested FRW weight.

---

## 5. Expansion and the replacement rule

```mathematica
PhysIntegrandExpandLoop[n]              (* Σ_g (−1)^#broken phi[g], over PhysDecLoop[n], 3^n−2 terms *)
PhysIntegrandExpandLoop[n] /. phi[g_] :> FormRationalLoop[g]    (* = PhysWavefunctionLoop[n] *)
```

`FormRationalLoop[g]` is the integrand of one graph for **all** decorations:
- oriented/broken (`>`,`<`,`.`): the **OFPT time integral** (each oriented edge sends `+Y` to its
  tail, `−Y` to its head and imposes `η_head>η_tail`; `"."` sends `+Y` to both; the integral is the
  sum over linear extensions of `∏_k 1/(partial energy sum)`). This carries the loop's
  **doubled-edge total energies** `Σ_v x_v + 2Y_e`.
- pinched `"="` (double edges): the rational coefficient `Det[∂ log f_i/∂x_j]` of `PhiFormLoop[g]`,
  exactly as the chain `FormRational`.

---

## 6. Physical integrand — two equal forms

```mathematica
(* partial-fractioned: 3^n−2 terms, one per graph *)
PhysWavefunctionLoop[n]                 (* no twist *)
PhysIntegrandLoop[n]                    (* = PhysTwistLoop[n] * PhysWavefunctionLoop[n] *)

(* compact: n·Catalan(n−1) terms (2 at the bubble, 6 at the triangle) *)
PhysWavefunctionMaxTubingsLoop[n]       (* no twist *)
PhysIntegrandMaxTubingsLoop[n]          (* = PhysTwistLoop[n] * the above *)
```

Both wavefunctions are equal (`Together` collapses either to the same rational). The bubble:

```mathematica
PhysWavefunctionMaxTubingsLoop[2]
(* = 4 Y_{1,2} Y_{2,1}
       / [ (X_1+Y_{1,2}+Y_{2,1}+x_1)(X_2+Y_{1,2}+Y_{2,1}+x_2)(X_1+X_2+x_1+x_2) ]
     · ( 1/(X_1+X_2+2Y_{1,2}+x_1+x_2) + 1/(X_1+X_2+2Y_{2,1}+x_1+x_2) )  *)
```
— eq (2.49)–(2.50) of arXiv:1709.02813 times the edge numerator `(2Y_{1,2})(2Y_{2,1})`.

The compact form cuts each loop edge `e_c` (opening the n-gon into a path), sums the chain
max-tubings of that path over the doubled total energy `B_full + 2Y_{e_c}`.

---

## 7. Counting

```mathematica
LoopCounts[2]   (* basis 10, physical 7, expanded 7, compact 2 *)
LoopCounts[3]   (* basis 50, physical 25, expanded 25, compact 6 *)
```

---

## 8. Quick start

```mathematica
Get["/absolute/path/0. package/frwloop.m"]
n = 3;
LoopCounts[n]
ContourBasisLoop[n]                   (* g -> gamma[g] over the no-inner-cycle basis *)
PhysContourExpandLoop[n]              (* conjectural gamma_phys in that basis *)
IntegrandBasisLoop[n]                 (* g -> φ_g over the no-inner-cycle basis *)
PhysIntegrandExpandLoop[n]            (* Σ (−1)^#broken phi[g], 25 terms *)
PhysWavefunctionLoop[n]              (* 25-term integrand *)
PhysWavefunctionMaxTubingsLoop[n]   (* 6-term compact form *)
```
