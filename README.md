# Erdos

A single Lean 4 workspace for mathematical research. Every project here builds against the same pinned Lean and Mathlib, and anything a project proves that is useful beyond that project moves into a shared library. Each new project starts with everything earlier projects proved, and none of it is rebuilt or copied.

Erdős problems are the first research program. The workspace is not limited to them.

## Projects

| Program | Project | Status | Verification |
| --- | --- | --- | --- |
| Erdős problems | [#336: exact orders of additive bases](Research/Erdos/P0336/README.md) | Proved, both formulations. Prior art credited. | [Jig #426](https://jig.so/p/426) |

## Shared library

| Area | Modules | Provides |
| --- | --- | --- |
| Fourier analysis | [`Analysis/Fourier/ZMod`](Mathematics/Analysis/Fourier/ZMod/) | Convolution and Parseval on `ZMod N`, box-kernel smoothing, and extraction of a large coefficient away from zero |
| Additive combinatorics | [`Combinatorics/Additive/TailDensity`](Mathematics/Combinatorics/Additive/TailDensity/) | Tail density in `ℤ × T` and growth of repeated sumsets until they cover all large heights |
| Geometry | [`Geometry`](Mathematics/Geometry/) | Triangle covering bounds for lattices in `ℤ²` |
| Natural numbers | [`Data/Nat`](Mathematics/Data/Nat/) | Least witnesses, pigeonhole, and two-digit expansions, without Mathlib |

## Building and verifying

From the repository root:

```sh
.agents/setup
export PATH="$HOME/.elan/bin:$PATH"
scripts/verify.sh
```

Setup installs the pinned toolchain and fetches the Mathlib cache for the modules in use. `lake build` builds both libraries. `scripts/verify.sh` also treats warnings as errors, rejects placeholders and imports from `Research/` into `Mathematics/`, and checks the statement and axioms of the published #336 theorem.
