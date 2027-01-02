# Contributing: donate your AI usage

This project rewrites a very large proof one small chunk at a time. If you have spare usage on Claude, Codex or another AI coding agent, you can spend it on a chunk and send the result as a pull request. You don't need to know the mathematics or Lean.

**Never send anyone your password, API key or login, including me.** You run the agent on your own computer, with your own account, and send only the files it writes.

## What it costs

One chunk is 1 to 9 files. Three recent chunks each used about 310,000 to 320,000 tokens and took 14 to 18 minutes with Claude Sonnet. Larger chunks will take more.

If you run out of usage halfway, that's fine. Send the finished files and say what is missing.

## Step by step

### 1. Pick a chunk

Open [QUEUE.md](QUEUE.md) and look for a chunk that is:

- marked `[ ]` (not `[~]`, which means running, or `[x]`, which means done), and
- ready: every chunk listed after "needs" is marked `[x]`, or it says "needs nothing".

The proof builds on itself, so only a few chunks are ready at any time. More open up as others finish.

### 2. Claim it

Open an issue titled `Claim Q029` (with your chunk's number) and say which AI model you will use. **Wait for a reply before you start**, so two people don't spend usage on the same chunk. If nothing arrives within three days of your claim being confirmed, the chunk may go to someone else.

### 3. Get the files

Fork this repository on GitHub, then:

```bash
git clone <your fork's URL> grh-in-calculus
cd grh-in-calculus
git checkout -b Q029
```

The agent also looks up names in Mathlib, Lean's mathematics library. This downloads the exact version we use, into a folder git ignores:

```bash
git init reference/mathlib-src
git -C reference/mathlib-src fetch --depth 1 https://github.com/leanprover-community/mathlib4 56a005855ea17e0b0958f73ec801ae140b0a1679
git -C reference/mathlib-src checkout FETCH_HEAD
```

You don't need to install Lean. You do need Python 3 for the checks in step 5.

### 4. Run your agent

Open your agent in the `grh-in-calculus` folder. Use a capable model: Claude Sonnet or better, or something similar. Paste this, with your chunk's number in place of `Q029`:

```text
You are writing chunk Q029 of a Lean 4 rewrite project. The project is the current folder.

First read AGENT_NOTES.md and BRIEF.md and follow both exactly. Then read DEFINITIONS.md,
DICTIONARY.md and GAPS.md, and the progress.md entries of the files yours import.

Your files are the ones listed under Q029 in QUEUE.md, in that order. The originals are under
original/grh/ and are read only. Write the new versions under rewrite/, at the same paths.
Each file needs its Lean file, its <Name>_paper.md, a progress.md entry and dictionary entries.

Keep every exported name and its full strength. Rebuild the definitions and proofs from calculus,
vector geometry and basic number theory. Copying the original, or adding a layer on top of it, is
not allowed. Search the web for literature and cite what you use.

Do not build, compile or run Lean. If a proof is too hard, leave a sorry with a one-line comment
saying what is missing; it must stand for a proof, never for part of a definition. Never skip a
file. Do not start other agents.

Finish with a short report: files written, sorries, changed definitions, statements weakened or
removed, and anything later chunks must know.
```

### 5. Run two quick checks

These only read text. They don't run Lean. Use the folder your files are in, for example:

```bash
python3 -I codex/check_copies.py Lib/Cyclotomic
python3 -I overlap/analyse.py Lib/Cyclotomic --decls
```

- The first should not report a missing paper or an import cycle for your files.
- In the second, the `near` column counts proofs that are nearly unchanged from the original, even if they were re-wrapped or renamed. If it lists any proofs, ask your agent to redo them with its own argument.

### 6. Send a pull request

```bash
git add rewrite progress.md DICTIONARY.md DEFINITIONS.md
git commit -m "Q029: <topic>"
git push -u origin Q029
```

Open a pull request titled `Q029: <topic>`. Include the model you used and your agent's final report. Be open about gaps: a chunk with marked `sorry`s is welcome, but a hidden gap costs everyone time.

## What gets accepted

- Only files from your chunk, plus new entries at the end of `progress.md` and `DICTIONARY.md` and in the "Added by chunks" part of `DEFINITIONS.md`. Please leave `QUEUE.md`, `GAPS.md`, `BRIEF.md`, `AGENT_NOTES.md`, `overlap/` and `original/` alone; I update those.
- Every file of the chunk, each with its `_paper.md`, unless you ran out of usage.
- New arguments, not copied proofs.
- No statement quietly made weaker. If one has to change, name it in the pull request.

It doesn't need to compile. That is a later stage.

## Other ways to help

- **You know the mathematics?** Pick any `_paper.md` in `rewrite/src`, check it against the Lean file beside it, and open an issue about anything wrong. This is very valuable, because no script here checks the mathematics.
- **You know a good elementary treatment** of something in [DICTIONARY.md](DICTIONARY.md) or [GAPS.md](GAPS.md)? Open an issue with the reference.
- **You want to fill `sorry`s or fix compile errors?** Those stages come after the rewrite. If you'd like to start early, open an issue naming the file first.

## License

By sending a pull request you agree that your contribution is under this project's [MIT License](LICENSE), and that you have the right to share it. Material taken from the original proof stays under Apache 2.0; see [NOTICE](NOTICE).

Thank you for helping.

Aayush Garg
