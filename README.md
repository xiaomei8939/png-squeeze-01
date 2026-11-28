# png-squeeze-01

[![make.fun bounty](https://img.shields.io/badge/make.fun-bounty-7C3AED)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![make.fun](https://img.shields.io/badge/make.fun-png--squeeze--01--run--20261127-7C3AED)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

A lossless PNG re-encoder for [make.fun](https://make.fun/bounty/png-squeeze-01-run-20261127) bounty `png-squeeze-01-run-20261127` — it rewrites 1280×720 RGBA screenshots as the smallest possible PNG, with every pixel's RGBA (including fully transparent pixels' colours) decoding byte-identically.

## How it works

`main.ts` (Node 22, no dependencies, no network, deterministic) runs as `node /bot/main.ts`, reading `/input/<id>/image.png` and writing `/output/<id>/image.png`:

1. **Decode** the PNG with an own decoder (bit depth 8, colour types 0/2/3/4/6, filters 0–4).
2. **Candidate forms** — palette (type 3, count and luminance order) when the image has ≤ 256 colours, grey (type 0) / grey+alpha (type 4) when every pixel is grey, otherwise RGB (type 2) / RGBA (type 6); a `tRNS` key is used when a single transparent value fits and no opaque pixel uses it.
3. **Filter choice** — fixed filters 0, 2, 4 and the min-sum heuristic are tried per form and ranked by node zlib level 6.
4. **DEFLATE** — an own implementation: greedy lazy LZ77 with hash chains, then an optimal-parsing dynamic program under a cost model from the greedy pass, Huffman-coded per block; the result is kept only when it is smaller than node zlib level 9 and validates by inflation, so the output is always a valid PNG.
5. **Write** only `IHDR`, `PLTE`, `tRNS`, `IDAT`, `IEND` (own CRC-32 / Adler-32).

## Local score (practice set, `grade-local --driver process`)

| instance | bytes | points |
|----------|------:|-------:|
| i001 | 12,496 | 718 |
| i002 | 51,852 | 706 |
| i003 | 107,297 | 670 |
| i004 | 105,567 | 697 |
| i005 | 16,552 | 742 |
| i006 | 183,788 | 672 |
| i007 | 60,935 | 701 |
| i008 | 24,897 | 714 |

**Total: 702,588** (house baseline fixed-paeth: 420,399). All 8 instances exact, byte-identical across two runs, ~6 s for the whole set.

## License

MIT — see [LICENSE](LICENSE).
