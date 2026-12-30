# Research record

Start with the [original research prompt](prompt.txt), the [review record](reviews.md), the [timeline by research role](timeline.md) and the [mathematical guide](mathematical-guide.md). The [current manuscripts](../README.md) contain the proposed proofs. They are research drafts awaiting independent mathematical review. An earlier referee note can describe a problem already corrected in a later version.

The [edition guide](editions/README.md) connects the simplified manuscripts to the reviewed sources. The [historical catalogue](../research-catalogue.md) covers the other manuscripts and results.

## Saved work

| Date in UTC | Notes and experiments | Version history and attribution |
| --- | --- | --- |
| 29 December 2026 | [364 linked working files](2026-12-29/index.md) including referee notes, alternative proofs, drafts, search programs and checks | [26 commits](2026-12-29/commits.md), [verification assignments](2026-12-30/verification/attribution.md) and [other assignments](2026-12-30/simplification/predecessors.md) |
| 30 December 2026 | [Working files by time and role](2026-12-30/index.md) | [Lead](2026-12-30/lead), [verification](2026-12-30/verification) and [simplification](2026-12-30/simplification) |

The first day includes shared project files as well as separate contributions. The index records the most recent saved version of each available work product. Earlier edits, unsaved work and individual authorship of every line cannot be recovered. The second day uses separate directories for each role.

The prompt is the user's initial mathematical request verbatim, including the original formula formatting. The [timeline](timeline.md) records the later three-squares question. The mathematical guide, reports and proof variants document the arguments, counterexamples and limitations. This archive excludes private reasoning traces, hidden instructions, unrelated files, third-party downloads, temporary build products and caches. The [transcripts](../transcripts) supplied separately by the user remain in their original directory.

## How to check the archive

From the repository root, run `python3 research-record/verify.py` with Python 3.9 or later. It checks the files in the dated subdirectories against their sizes and SHA-256 hashes. Each dated inventory gives both source and archived hashes. Two files from 29 December have relative links adjusted for their new location. All other indexed files from that day are byte copies.

Some historical scripts edit files in place, require old versions of a manuscript or read temporary data. Treat them as records of experiments. Run them only in a disposable copy with the relevant inputs. For the reproducible mathematical checks, use the [main build instructions](../README.md) and [current checkers](../checks). A successful computation certifies only the stated finite calculation.
