# Graphical coactions for FRW integrals

Wolfram Language code for graphical coactions, contour and function bases, and explicit calculations of Friedmann–Robertson–Walker wavefunction integrals.

The code accompanies:

- A. McLeod, A. Pokraka and L. Ren, *A Graphical Coaction for FRW Wavefunction Coefficients*, [arXiv:2603.25703](https://arxiv.org/abs/2603.25703).
- A. J. McLeod, A. Pokraka and L. Ren, *A Graphical Coaction for FRW Integrals from Partial/Relative Twisted (Co)homology*, [arXiv:2606.13627](https://arxiv.org/abs/2606.13627).
- A. J. McLeod, A. Pokraka and L. Ren, *An Exact Formula for Near-de Sitter Wavefunction Symbols*, [arXiv:2612.00489](https://arxiv.org/abs/2612.00489).

## Requirements

- [NumPolyLog](https://github.com/munuxi/Multiple-Polylogarithm)

## Included files

- `symbology.m`
- `frwbasis.m`
- `frwloop.m`
- `frwbasis-manual.md`
- `frwloop-manual.md`
- `frw-manual.nb`

Install NumPolyLog separately, then load `symbology.m`, `frwbasis.m`, and `frwloop.m` in that order. The Markdown files are reference manuals; `frw-manual.nb` is the runnable combined chain/loop manual.

## Core calculation

- `examples/general_solution_ansatz_zonotope_expansion_to_share.nb` — the collaboration-facing physical-contour and multiple-polylogarithm calculation.

## Authors

Andrew J. McLeod, Andrzej Pokraka and Lecheng Ren
