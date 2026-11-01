"""Exact checks for the note's transparent two-worker illustration."""

from fractions import Fraction as Q


def summaries(hours: tuple[Q, Q], saved: tuple[Q, Q]) -> tuple[Q, Q]:
    mean_of_ratios = sum((y / h for y, h in zip(saved, hours)), Q(0)) / 2
    ratio_of_totals = sum(saved, Q(0)) / sum(hours, Q(0))
    return mean_of_ratios, ratio_of_totals


def exposure_set(saving_share: Q, speed_low: Q, speed_high: Q) -> tuple[Q, Q]:
    if not (Q(0) <= speed_low <= speed_high <= Q(1)) or speed_high == 0:
        raise ValueError("Invalid speed support.")
    if saving_share < 0 or saving_share > speed_high * (1 + saving_share):
        raise ValueError("Saving share is incompatible with speed support.")
    upper = Q(1) + saving_share
    if speed_low > 0:
        upper = min(upper, saving_share / speed_low)
    return saving_share / speed_high, upper


def run() -> None:
    hours = Q(10), Q(40)
    first = summaries(hours, (Q(1), Q(0)))
    second = summaries(hours, (Q(0), Q(4)))
    assert first == (Q(1, 20), Q(1, 50))
    assert second == (Q(1, 20), Q(2, 25))
    assert exposure_set(first[1], Q(1, 4), Q(1, 2)) == (Q(1, 25), Q(2, 25))
    assert exposure_set(second[1], Q(1, 4), Q(1, 2)) == (Q(4, 25), Q(8, 25))
    assert exposure_set(Q(1, 50), Q(0), Q(1, 2)) == (Q(1, 25), Q(51, 50))
    try:
        exposure_set(Q(2), Q(0), Q(1, 2))
    except ValueError:
        pass
    else:
        raise AssertionError("Incompatible saving share should refute the model.")
    print("Exact two-worker and conditional exposure checks: PASS")


if __name__ == "__main__":
    run()
