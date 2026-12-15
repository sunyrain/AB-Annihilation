# Literature search for two-species annihilation in three dimensions

The search on 15 December 2026 concerned continuous-time random walks on the cubic lattice. Both jump rates are positive and unequal. Like particles coexist, opposite particles annihilate in pairs and there is no input. We looked for matching density bounds for independent, balanced initial data and for results on total minority occupation time in the subcritical regime.

## Coverage

| Source | Available dates | Category entries | Distinct arXiv IDs | Distinct matching IDs |
| --- | --- | ---: | ---: | ---: |
| Monthly listings, titles | November and the available part of December 2026 | 3,781 | 3,443 | 13 |
| Archived RSS feeds, titles and abstracts | Available weekdays from 16 November to 14 December 2026, including updates | 3,520 | 3,033 | 71 |

The two sources overlap, sometimes with different dates or revisions. Adding the rows would double-count papers. Neither row measures the number of new submissions in a month. We searched math.PR, cond-mat.stat-mech and math-ph. The latest announcements visible in all three categories were dated 14 December. Coverage of 15 December and of unannounced or unindexed papers is incomplete.

### Monthly listings

[catalog_sources.tsv](catalog_sources.tsv) lists the six pages. We extracted the index, arXiv ID and title in batches, checked overlapping entries for consistency and reassembled each page by index. In [catalog_titles.tsv](catalog_titles.tsv), the index runs from one to the advertised total on each page and IDs are unique within each page. The three categories above contributed 982, 623 and 1,089 entries in November and 386, 265 and 436 in December. The live pages can change. The script searches each saved title and writes deduplicated matches to [catalog_hits.tsv](catalog_hits.tsv).

### RSS feeds

The [archived feeds](https://github.com/ehijano/rss_fetch/tree/b91d438c515f0449529375d61d4dbf97dd44387f/rss_data) are from the 14 December snapshot. [rss_sources.tsv](rss_sources.tsv) gives paths, availability, counts and checksums by weekday and category. Dates use the calendar day in each channel’s `pubDate`. All three feeds were accessible on 16, 23–27 and 30 November and on 1–4, 7–11 and 14 December. The three feeds on 27 November were empty. Snapshots were unavailable for 17–20 November and 15 December. Those gaps say nothing about publication activity. Weekends are excluded.

Of 51 XML files, 48 contained entries. The categories contributed 1,252, 854 and 1,414 entries. The announcement counts were 904 new, 1,261 cross, 545 replace and 810 replace-cross. The 3,232 distinct ID and revision pairs correspond to 3,033 arXiv IDs.

[rss_records.tsv](rss_records.tsv) records each date, category, index, ID, revision and matching rule. Each title and abstract was screened separately before deduplication. A match in either field counted. [rss_hits.tsv](rss_hits.tsv) groups all matching revisions and rules by ID and gives the latest matching title. The files contain neither abstracts nor full papers.

## Reproduction

Use Python 3.9 or later with assertions enabled. The standard library suffices. From this directory, check the listing indices, screen the saved titles and verify RSS counts, indices, revisions and matching IDs.

```sh
python3 audit.py --out recheck
```

To rescreen RSS titles and abstracts, fetch the 51 XML files. The script checks SHA-256 digests, channel dates and IDs. Omit `--download` to reuse previously downloaded XML.

```sh
python3 audit.py --out recheck --xml-dir rss_cache --download
```

Compare the regenerated `catalog_sources.tsv`, `catalog_hits.tsv`, `rss_sources.tsv`, `rss_records.tsv` and `rss_hits.tsv` with the corresponding files here. See `RULES` in [audit.py](audit.py) for the exact regular expressions. The search includes annihilat, Bramson and Lebowitz, parking, rate or diffusivity differences, two-type, two-species, reaction-diffusion and A+B. The broad filters retain unrelated hits for review.

## Selected matches

| arXiv | Main distinction |
| --- | --- |
| [2611.17570](https://arxiv.org/abs/2611.17570) | A single pair of opposite topological charges on a punctured two-dimensional torus with anchoring. |
| [2611.20426](https://arxiv.org/abs/2611.20426) | Scheduling numerical cancellation in a Wigner branching random walk simulation. |
| [2611.21186](https://arxiv.org/abs/2611.21186) | Single-species annihilation and coalescence on a one-dimensional ring. |
| [2611.30382](https://arxiv.org/abs/2611.30382) | Two-type Richardson growth in two dimensions with unequal infection rates. |
| [2611.35879](https://arxiv.org/abs/2611.35879) | Critical behaviour in quantum circuits related to one-dimensional branching annihilating walks. |
| [2611.36307](https://arxiv.org/abs/2611.36307) | Optimal stopping for one decision maker observing parking spaces. |
| [2611.41824](https://arxiv.org/abs/2611.41824) | Order preservation in one-dimensional two-type PushASEP. |
| [2612.02593](https://arxiv.org/abs/2612.02593) | Two-body losses in a one-dimensional quantum lattice gas. |
| [2612.13045](https://arxiv.org/abs/2612.13045) | Two species with equal diffusivities and continuous injection, focusing on steady states and correlations. |
| [2612.13284](https://arxiv.org/abs/2612.13284) | Two-type branching Brownian motion with immigration and local competition. |

Within this scope we found no direct duplicate of the target theorem. The search can miss results confined to a paper’s body, works without the selected keywords, papers in other categories and unpublished material. It cannot establish priority or certify a proof.
