# Protocol Lab on the public eCash 2 release

What runs: the kernel (protocol_lab/, modes 1, 1.5, 2 and 2.5) and the eCash 2 node, control and wallet roles
(pl10_ecash2/). The eCash 2 package is the public release, copied unchanged under vendor_ecash2_pub/ecash2/. The lab
follows the public release as it is updated, and is retested before each step.

Everything here is a laboratory run: placements are processes and TCP links on 127.0.0.1 (or host agents on other
machines). In every mode the lab's control component decides strikes.

Lab glue note: the release's stake book does not survive pickle, and the lab sends rosters to node processes by
pickle, so pl10_ecash2/__init__.py registers a reducer for it. The release itself is unchanged.

Run (Python 3.10+): pip install -r requirements.txt; python3 run_tests.py; python3 bench_pay_fold.py
