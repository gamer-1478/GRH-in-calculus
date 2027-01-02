# GRH in calculus

A rewrite of a Lean 4 proof of the Riemann Hypothesis and the Generalized Riemann Hypothesis (GRH) for Dirichlet L-functions, using only three kinds of mathematics:

1. **Calculus and analysis**: limits, integrals, series, Fourier transforms, Gaussian integrals, inequalities.
2. **Vector geometry and linear algebra**: vectors, inner products, matrices, determinants as volumes, lattices.
3. **Basic number theory**: primes, congruences, Dirichlet characters, counting.

**Status: unfinished, and only partly compiled.** This repository does not yet prove anything by itself. See [Status](#status).

**Want to help?** You can donate some of your Claude, Codex or other AI usage by rewriting one chunk of files. See [CONTRIBUTING.md](CONTRIBUTING.md).

## Where the original proof comes from

The original is in [`original/grh`](original/grh). It is not my work. It is the readable edition of [lsernau/grh-lean](https://github.com/lsernau/grh-lean), published by Anthropic and based on [Levent Alpöge's proof, with Claude](https://alpo.ge/remark.pdf). Its authors report that Lean accepts it using only the three standard axioms, and that no mathematician has read it through. I have not rebuilt it to check this.

It is about 477,000 lines in 803 Lean files, and it relies on adeles, automorphic forms, étale and p-adic cohomology, Shimura varieties and class field theory. Few people can follow all of that.

This project is independent. It is not affiliated with or endorsed by Anthropic or the authors of the original.

## My goals

- **Force the whole proof into elementary language.** Every abstract object gets a concrete model, and the argument is redone with that model. A comment that explains the abstract version does not count.
- **Keep it a real Lean proof.** The final theorems stay exactly as they are in [`Statements.lean`](rewrite/src/Statements.lean). Everything behind them can change.
- **Make it readable for someone who knows calculus.** Every Lean file has a short `_paper.md` next to it that says what the file proves, which models it uses and what is still open.
- **End with no gaps**: no `sorry` (Lean's marker for a missing proof), and a build that Lean accepts.

Some examples of the translation:

| In the original | In the rewrite |
|---|---|
| Finite places of a number field | Residues modulo a prime |
| Integration over a quotient group | An ordinary integral over one tile of a tiling |
| Cohomology classes | Explicit functions on chains of maps, modulo the trivial ones |
| The Weil representation | Explicit integrals, like a Fourier transform |

The full list is in [DICTIONARY.md](DICTIONARY.md).

## Status

As of 2 January 2027:

- 146 of the 803 files have a rewritten version, plus one new concept file (GaussianSummation). The rest are waiting in [QUEUE.md](QUEUE.md).
- Those files contain 251 `sorry`s, in 34 files.
- 127 proofs in 49 files are still close to the original's and need a new argument. They are listed in [overlap/README.md](overlap/README.md).
- At the last full check, 62 of the 147 files compiled in Lean, some of them with `sorry`s. They are listed in [COMPILES.md](COMPILES.md), and the rest in [DOES_NOT_COMPILE.md](DOES_NOT_COMPILE.md).

The plan has three stages:

1. Rewrite every file. Gaps are allowed if they are marked. **We are here**, and compile fixes have started alongside.
2. Fill the `sorry`s, starting with the ones listed in [GAPS.md](GAPS.md).
3. Make everything compile, and check which axioms it uses.

Some steps may turn out to have no elementary version at the strength the proof needs. Those will be recorded in GAPS.md, not hidden.

The rewrite is written by AI models, mostly Claude Sonnet, and checked by scripts that look for copied proofs and missing imports. Those scripts do not check the mathematics.

## What is in here

| Path | What it is |
|---|---|
| [`rewrite/`](rewrite) | The rewrite, as a Lean project. Same file paths as the original. |
| [`original/grh/`](original/grh) | The original proof, unchanged. Start with its [GUIDE.md](original/grh/GUIDE.md). |
| [QUEUE.md](QUEUE.md) | The chunks of work, in order, with what is done, running and open. |
| [BRIEF.md](BRIEF.md), [AGENT_NOTES.md](AGENT_NOTES.md) | The instructions every AI agent follows. |
| [DEFINITIONS.md](DEFINITIONS.md), [DICTIONARY.md](DICTIONARY.md) | What each shared object has become. |
| [GAPS.md](GAPS.md) | Weakened or missing statements, and gaps to fill first. |
| [progress.md](progress.md) | A log entry for each rewritten file. |
| [`overlap/`](overlap) | Files that still share too much with their originals, and why. |

## License

My work and the contributions to this project are under the [MIT License](LICENSE).

The original proof in `original/` is under the [Apache License 2.0](original/LICENSE), copyright 2026 Anthropic, PBC, and stays under it. The rewrite is based on that proof, so any parts it still shares with it, such as theorem statements, stay under Apache 2.0 too. Details are in [NOTICE](NOTICE).

---

Aayush Garg
