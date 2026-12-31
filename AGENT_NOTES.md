# Standing notes for chunk agents (additions to BRIEF.md)

- Read BRIEF.md, DEFINITIONS.md, DICTIONARY.md and GAPS.md before you start. In progress.md, read the entries of the files yours import (grep for them); you need not read all of it.
- **Changed definitions:** many shared objects now have a new concrete definition, listed in DEFINITIONS.md. For everything your files import, open the version in rewrite/src if it exists, not the original, and write against that. The original tells you the goal and the argument; rewrite/src tells you what the objects are now.
- **Same core idea:** a new definition must describe the same object, with the same role and key properties, in concrete terms. Do not replace it by a different or weaker notion. If you change a shared definition, prove (or state) the lemmas that give later files the properties the original offered, and append a line to DEFINITIONS.md.
- Write every `.lean` file of the chunk, each with its `<Name>_paper.md` and one progress.md entry. Append DICTIONARY.md entries as soon as each file is written. Append with `cat >> … <<'EOF'`.
- Do not edit QUEUE.md, anything in overlap/, BRIEF.md, GAPS.md, this file, or files of other chunks. Nothing under codex/ is yours.
- **Names and strength:** keep exported names wherever possible. Grep original/grh/src and rewrite/src for how each export is used before changing a signature. Keep the original strength of every statement that a later file uses. If you must weaken or drop one, name it in progress.md and in your report, with the files that use it.
- **Imports:** keep `import Lib.Base` where the original has it. No import cycles.
- **Mathlib lookup:** the source at the project's exact version is in reference/mathlib-src/Mathlib/ (reading only). Grep there for lemma names and signatures before using them.
- **Copying:** `python3 -I "codex/check_copies.py" <path prefix under src>`, run from the project folder, prints the share of code lines identical to the original, and any import cycle. It compiles nothing. Shared statement lines are fine; copied proofs are not. Do not lower the number by renaming or reformatting: give your own argument. `python3 -I overlap/analyse.py <prefix> --decls` names the proofs that are still the original's; fix those before you finish.
- **Overlap reasons:** in your report, for each file above 35% or with copied proofs, say why (statements only, forced one-line steps, or copied because time ran short). An honest "copied" is useful.
- **Literature:** a few web searches per topic (load WebSearch via ToolSearch if needed). Mark any source cited from memory or seen only as a search result.
- **No building:** do not run lake, lean or any build. `sorry` with a one-line comment is fine where a proof is long, but never skip a file or main result.
- Do the work yourself, without spawning other agents.
- **Final report:** files written; sorry count and comparison share per file; main results that are only stated; statements weaker than the original; new dictionary and DEFINITIONS.md entries; renamed or removed exports; what later chunks must know; anything unfinished.
