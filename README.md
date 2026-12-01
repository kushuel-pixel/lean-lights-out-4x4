# Exact worst-case distances for 4×4 Lights Out

Lean proves that the worst shortest solutions on the four representative boards take **7 moves** with no hole, **8** with a corner hole, **7** with a non-corner edge hole, and **8** with an interior hole. A move toggles the pressed cell and its orthogonal neighbors; a hole has no button or light. The maximum ranges over solvable configurations only.

[日本語の説明・証明の流れ・再現手順](README_ja.md)

The four exact bounds are in [LightsOutLower.lean](LightsOutLower.lean). The [axiom audit](EXACT_CHECK.log) reports only `propext` and `Quot.sound`. No Mathlib or external SAT solver is needed. The formal statements use press masks for the four fixed boards; the symmetry reduction and the equivalence with arbitrary press sequences are explained separately in the Japanese guide.

## Reproduce

With Elan and Lean 4.35.0, from the repository root:

```sh
export LEAN_PATH="$PWD"
lean -j1 -M 1200 -o LightsOutStructure.olean LightsOutStructure.lean
lean -j1 -M 1200 LightsOutLower.lean
```

In PowerShell, use `$env:LEAN_PATH = $PWD.Path` instead of `export`. Separately, `node verify.cjs` compares exhaustive enumeration with breadth-first search.
