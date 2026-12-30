# Research record

Start with the [conversation](chat/README.md), the [original research prompt](prompt.txt), the [review record](reviews.md), the [timeline by research role](timeline.md) and the [mathematical guide](mathematical-guide.md). The [current manuscripts](../README.md) contain the proposed proofs. They are research drafts awaiting independent mathematical review. An earlier referee note can describe a problem already corrected in a later version.

The [edition guide](editions/README.md) connects the simplified manuscripts to the reviewed sources. The [historical catalogue](../research-catalogue.md) covers the other manuscripts and results.

## Conversation and working files

The [timestamped transcript](chat/transcript.txt) and [structured copy](chat/messages.jsonl) cover the recovered user-facing conversation through the [recorded cutoff](chat/README.md). The [supplement inventory](supplement/README.md) lists 655 working file entries held separately in the local workspace, including intermediate TeX drafts, programs, earlier numerical data and original versions of the two notes whose relative links were adjusted. These entries can overlap with the dated records.

## Saved work

| Date in UTC | Notes and experiments | Version history and attribution |
| --- | --- | --- |
| 29 December 2026 | [364 linked working files](2026-12-29/index.md) including referee notes, alternative proofs, drafts, search programs and checks | [26 commits](2026-12-29/commits.md), [verification assignments](2026-12-30/verification/attribution.md) and [other assignments](2026-12-30/simplification/predecessors.md) |
| 30 December 2026 | [1,047 working files by time and role](2026-12-30/index.md) | [Lead](2026-12-30/lead), [verification](2026-12-30/verification) and [simplification](2026-12-30/simplification) |

The first day includes shared project files as well as separate contributions. The index records the most recent saved version of each available work product. Earlier edits, unsaved work and individual authorship of every line cannot be recovered. The second day uses separate directories for each role.

The prompt is the user's initial mathematical request verbatim, including the original formula formatting. The [timeline](timeline.md) records the later three-squares question. The mathematical guide, reports and proof variants document the arguments, counterexamples and limitations. This archive excludes private reasoning traces, hidden instructions, unrelated files, third-party downloads, temporary build products and caches. The [transcripts](../transcripts) supplied separately by the user remain in their original directory.

## How to check the archive

From the repository root, run `python3 research-record/verify.py` with Python 3.9 or later. It verifies the dated inventories, the supplementary inventory, the transcript checksums and the correspondence between the two transcript formats. It also checks that the proof sections in the finite-colour and density papers agree with the preserved editions. Each dated inventory gives both source and archived hashes. Two files from 29 December have relative links adjusted for their new location. All other indexed files from that day are byte copies.

Some historical scripts edit files in place, require old versions of a manuscript or read temporary data. Treat them as records of experiments. Run them only in a disposable copy with the relevant inputs. For the reproducible mathematical checks, use the [build instructions](../research-catalogue.md#reproducing-the-files) and [current checkers](../checks). A successful computation certifies only the stated finite calculation.
