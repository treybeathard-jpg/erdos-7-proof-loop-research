# Google Colab replay of the Erdős #7 certificates

On December 3, 2026, one standard Google Colab CPU runtime ran all three code cells of the [independent certificate notebook](Erdos7-independent-certificate-replay.ipynb). The hosted backend reported Linux x86_64 and Python 3.13.18. The replay took 2.649 seconds inside the runtime and exited successfully.

| Prime blocks | Exact upper bound | Stage summaries matched |
| ---: | ---: | ---: |
| 21 | `993568050649228033/1000000000000000000` | 21 |
| 45 | `999988478208401587/1000000000000000000` | 45 |
| 85 | `31078461110923373/31250000000000000` | 85 |

All three bounds are strictly below 1. All 151 stage summaries matched the expected digests. The hosted runner verified the notebook SHA-256 `282e96dfdaae6af48b2d955fa931029b528059eb703651bb9cced8dd6d4eb49b` before executing its source cells. This replay checks the independent positive-mixture implementation on the same frozen schedules as the local run.

Colab CLI 0.8.0 confirmed termination of the named runtime after the replay. The follow-up scoped session list showed no active sessions. The run was private and used the existing allocation.
