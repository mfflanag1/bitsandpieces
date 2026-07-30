#!/usr/bin/env python3
"""Vectorized exact parkability counts for heuristic counterexample search."""

from __future__ import annotations

import numpy as np

try:
    from .core import validate_values
except ImportError:
    from core import validate_values


class FastParkability:
    def __init__(self, n: int = 4, m: int = 8) -> None:
        if type(n) is not int or n < 2 or type(m) is not int or m < 1:
            raise ValueError("n >= 2 and m >= 1 are required")
        self.n = n
        self.m = m
        self.subset_count = 1 << m
        subsets = np.arange(self.subset_count, dtype=np.int64)
        goods = np.arange(m, dtype=np.int64)
        self.bits = ((subsets[:, None] >> goods) & 1).astype(bool)
        self.base_masks = []
        assignments = np.arange(n ** (m - 1), dtype=np.int64)
        powers = n ** np.arange(m - 1, dtype=np.int64)
        choices = (assignments[:, None] // powers) % n
        rows = np.arange(len(assignments))
        for floater in range(m):
            masks = np.zeros((len(assignments), n), dtype=np.int64)
            for position, good in enumerate(
                candidate for candidate in range(m) if candidate != floater
            ):
                masks[rows, choices[:, position]] |= 1 << good
            self.base_masks.append(masks)
        complete_indices = np.arange(n**m, dtype=np.int64)
        complete_choices = (complete_indices[:, None] // (n**goods)) % n
        self.complete_masks = np.zeros((len(complete_indices), n), dtype=np.int64)
        complete_rows = np.arange(len(complete_indices))
        for good in range(m):
            self.complete_masks[complete_rows, complete_choices[:, good]] |= 1 << good
        sizes = np.stack(
            [(complete_choices == agent).sum(axis=1) for agent in range(n)],
            axis=1,
        )
        self.complete_shape_codes = (
            np.sort(sizes, axis=1)[:, ::-1]
            @ (10 ** np.arange(n - 1, -1, -1, dtype=np.int64))
        )

    def _tables(
        self, values: tuple[tuple[int, ...], ...]
    ) -> tuple[np.ndarray, np.ndarray]:
        matrix = np.asarray(values, dtype=np.int64)
        totals = matrix @ self.bits.T
        maximum = int(matrix.max()) + 1
        masked = np.where(
            self.bits[None, :, :],
            matrix[:, None, :],
            maximum,
        )
        minima = masked.min(axis=2)
        minima[:, 0] = 0
        return totals, totals - minima

    def landscape(self, raw_values: list[list[int]] | tuple[tuple[int, ...], ...]) -> dict:
        values = validate_values(
            raw_values,
            expected_n=self.n,
            expected_m=self.m,
            lower=1,
        )
        totals, thresholds = self._tables(values)
        row_totals = np.asarray([sum(row) for row in values], dtype=np.float64)
        by_floater_host = [[0] * self.n for _ in range(self.m)]
        positive_margin_sum = 0
        normalized_margin_sum = 0.0

        for floater, masks in enumerate(self.base_masks):
            base_margin = np.full(len(masks), np.iinfo(np.int64).max, dtype=np.int64)
            normalized_base_margin = np.full(len(masks), np.inf)
            for observer in range(self.n):
                own = totals[observer, masks[:, observer]]
                for target in range(self.n):
                    if observer != target:
                        slack = own - thresholds[observer, masks[:, target]]
                        base_margin = np.minimum(
                            base_margin,
                            slack,
                        )
                        normalized_base_margin = np.minimum(
                            normalized_base_margin,
                            slack / row_totals[observer],
                        )

            for host in range(self.n):
                margin = base_margin.copy()
                normalized_margin = normalized_base_margin.copy()
                enlarged = masks[:, host] | (1 << floater)
                for observer in range(self.n):
                    if observer != host:
                        own = totals[observer, masks[:, observer]]
                        slack = own - thresholds[observer, enlarged]
                        margin = np.minimum(
                            margin,
                            slack,
                        )
                        normalized_margin = np.minimum(
                            normalized_margin,
                            slack / row_totals[observer],
                        )
                valid = margin >= 0
                count = int(valid.sum())
                by_floater_host[floater][host] = count
                positive_margin_sum += int((margin[valid] + 1).sum())
                normalized_margin_sum += float(normalized_margin[valid].sum())

        return {
            "parkable_triple_count": sum(map(sum, by_floater_host)),
            "parkable_triple_count_by_floater_host": by_floater_host,
            "positive_margin_sum": positive_margin_sum,
            "normalized_margin_sum": normalized_margin_sum,
        }

    def complete_efx0_landscape(
        self,
        raw_values: list[list[int]] | tuple[tuple[int, ...], ...],
    ) -> dict:
        values = validate_values(
            raw_values,
            expected_n=self.n,
            expected_m=self.m,
            lower=1,
        )
        totals, thresholds = self._tables(values)
        row_totals = np.asarray([sum(row) for row in values], dtype=np.float64)
        margin = np.full(
            len(self.complete_masks),
            np.iinfo(np.int64).max,
            dtype=np.int64,
        )
        normalized_margin = np.full(len(self.complete_masks), np.inf)
        for observer in range(self.n):
            own = totals[observer, self.complete_masks[:, observer]]
            for target in range(self.n):
                if observer == target:
                    continue
                slack = own - thresholds[observer, self.complete_masks[:, target]]
                margin = np.minimum(margin, slack)
                normalized_margin = np.minimum(
                    normalized_margin,
                    slack / row_totals[observer],
                )
        valid = margin >= 0
        shape_codes, shape_counts = np.unique(
            self.complete_shape_codes[valid],
            return_counts=True,
        )
        return {
            "complete_efx0_count": int(valid.sum()),
            "complete_efx0_count_by_shape": {
                str(code): int(count)
                for code, count in zip(shape_codes, shape_counts)
            },
            "positive_margin_sum": int((margin[valid] + 1).sum()),
            "normalized_margin_sum": float(normalized_margin[valid].sum()),
        }
