# Dimension 7 phase 0

See **Dim 7 phase 0** in [../NOTES.md](../NOTES.md). This is a measurement and
validation experiment, with a separate finite orbit-capacity certificate.
No Lean changes, push, or merge.

From the repository root:

```sh
cc -D_DEFAULT_SOURCE -O3 -std=gnu11 -Wall -Wextra -Werror \
  problems/apn-permutations/dim8/scripts/apn8_search.c -lm -o /tmp/apn7_search
python3 problems/apn-permutations/dim7/scripts/reductions.py
```

Long scripts must use the detached wrapper below. The retained shell is needed
on execution hosts that reap children when the tool's namespace exits; poll
the returned tool session separately.

```sh
setsid nohup python3 problems/apn-permutations/dim7/scripts/validate.py \
  /tmp/apn7_search > problems/apn-permutations/dim7/results/validation.log 2>&1 < /dev/null &
apn7_job_pid=$!
wait "$apn7_job_pid"
```

Then run `validate_complete.py`, `check_engine.py`, `construct_t2.py`,
`construct_t3.py`, and `finalize_validation.py`, each with the same binary
argument. The initial capped attempts are retained, even where unsuccessful.
`validate_extra.py` and `relaxed_t2.py` reproduce optional bounded attempts;
these are not required for the final gate. Only `validation_gate.json` reports
whether every requirement has passed. Do not infer that from `validation.json`,
which records the original attempts and can legitimately say false.

The required non-vacuity witnesses are DU=4 and use the same APN fixed presets
as the measured trees. Hints prioritize these known constructions; they are
never used in APN measurements. The T1 orbit-capacity obstruction (DU≥4) has
been checked independently of the search. It is not a novelty claim.
