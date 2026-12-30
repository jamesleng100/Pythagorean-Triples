# Inventory of additional working files

The [dated archive](../README.md) contains the main mathematical notes, reviews and programs. The [inventory](inventory.tsv) lists another 655 working file entries retained in the local workspace. Each row records the file name, last save in UTC, size and SHA-256 digest. Some entries repeat earlier versions. The prefix `temporary/` identifies files saved outside the main project directory.

The public repository contains this inventory and [checksums](SHA256SUMS). The four compressed bundles are separate local files. They include historical experiments and build snapshots. None is needed for the current manuscripts.

| Local bundle | Entries | Corresponding public record |
| --- | ---: | --- |
| `drafts.tar.xz` | 289 | [Manuscript editions](../editions/README.md), [Hexagon changes](../hexagon-v2.md) and [density source used in reports 360–362](https://github.com/jamesleng100/Pythagorean-Triples/blob/5ec1465c1940b982070e8b3f029dcef2ea6cdb06/square-density.tex) |
| `experiments.tar.xz` | 350 | [Earlier programs and drafts](../2026-12-29/index.md), [finite-order results](../2026-12-30/lead/finite-orders.md) and [checks](../../checks) |
| `arrays-review.tar.xz` | 12 | [Review programs](../2026-12-29/verification-tools) |
| `arrays-sdp.tar.xz` | 4 | [Earlier search for quantitative bounds](../../research-catalogue.md#three-squares-in-arithmetic-progression) |

The local files are in `exploration/closing-supplement/` in the original workspace. With access to them, run `python3 research-record/supplement/verify.py exploration/closing-supplement` from the root to check every member without extracting files or executing programs. With no argument, the checker validates the inventory alone. Treat historical programs and serialized data, including Python pickles, as untrusted data.

The intermediate TeX assemblies include experimental drafts and obsolete references. Use the [current papers](../../README.md) for the proposed results. The reconstructed Hexagon variants derive from [Hexagon 2612.11841v2](https://hexagonmath.org/2612.11841v2), communicated by James Leng, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
