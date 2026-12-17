# Mathematical research in Lean

One Lean 4 workspace for research projects and the mathematics they share.
Each project keeps its statement, proof, notes, and prior work together.

| Problem | Result | Proof | Verification |
| --- | --- | --- | --- |
| [Erdős #336](https://www.erdosproblems.com/336) | The maximal exact order divided by `r²` tends to `1/3` in both formulations. | [Statement and notes](Research/Erdos/P0336/README.md) | [Jig #426 · prior art](https://jig.so/p/426) |

## Layout

- [Mathematics](Mathematics/) holds reusable results. These modules can import
  Mathlib and one another, but never a research project.
- [Research](Research/) groups projects by topic. Start a project with a
  `Statement.lean` and expose its main theorem through `Solution.lean`.
  Move results shared across projects into `Mathematics/`.
- [`docs/TigerStyle.md`](docs/TigerStyle.md) sets the proof and review
  conventions.

## Verify

From the repository root:

```sh
.agents/setup
export PATH="$HOME/.elan/bin:$PATH"
scripts/verify.sh
```

`.agents/setup` installs the pinned Lean toolchain and the Mathlib cache.
`lake build` alone builds every module. The verification script also checks
the import boundary, rejects placeholders, and checks the statement and
axiom dependencies of the published theorem.
