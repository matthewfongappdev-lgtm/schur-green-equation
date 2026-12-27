# One green equation and the Ramsey numbers for x + y = z, x + y = z, x_1 + ... + x_k = y

Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026. The proof was found with AI assistance (Claude and GPT) and checked in Lean. No human referee has checked the result.

**Source.** [arXiv:2612.27463](https://arxiv.org/abs/2612.27463), on whether restricting the third colour to the single equation x + y + (k − 2)z = t preserves the threshold S(3;2,2,k) and its extremal colourings.

For k ≥ 6 not congruent to 6, 7, 8 or 9 modulo 11, the restricted rule first fails at the published full threshold only for k = 10, 11 and 12; for k = 10 and 11 the extremal colourings agree, while k = 12 has extra ones; and for every k ≥ 30 restricted colourings exist on every interval shorter than 10(k − 2) (`P073.main_theorem`). The comparison takes the published formula for the full threshold as a hypothesis. Partial result.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P073.lean` against a pinned Mathlib, confirms that the files contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P073.main_theorem` use only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proofs with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/schur-green-equation
cd schur-green-equation
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorems are machine-checked.
