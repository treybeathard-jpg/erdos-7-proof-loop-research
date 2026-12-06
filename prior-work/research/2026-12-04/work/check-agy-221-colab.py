"""Verify Agy's privately hosted directed count bounds and phase thresholds."""
import json
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import runpy
import sys

base=Path(__file__).resolve().parent
source=Path(sys.argv[1]).resolve()
host=json.loads(source.read_text(encoding='utf-8-sig'))
oracle=runpy.run_path(str(base/'independent-221-classification.py'))
hist=runpy.run_path(str(base/'verify-221-phase-transitions.py'))['hist']
names={'ordinary_pure17':'ordinary','effective289_at_most_3':'square','no_new_4913':'cube'}
meta=host['metadata']
assert meta['system']=='Linux' and meta['prefix_limit']==16000 and meta['scalar_limit']==300000
assert meta['core_sha256']=='7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27'
assert meta['schedule_sha256']=='1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a'
expected={}
for name in names.values():
    expected.update({(name,r['n221'],r['n2431']):Q(r['linear_estimate']) for r in oracle['profile'](name,oracle[name])})
from_original=[json.loads(line) for line in (base.parent/'outputs/S4-221-branch-native.jsonl').read_text(encoding='utf-8-sig').splitlines()]
controls={('square',3,4):Q(from_original[1]['branch_native_upper']),('cube',3,4):Q(from_original[2]['branch_native_upper'])}
actual={}
for row in host['count_grid_75_cells']:
    cap=names[row['cap_name']]
    key=(cap,row['b221'],row['b2431'])
    assert key not in actual
    exact=Q(row['branch_native_upper'])
    model=expected[key]
    assert abs(exact-model)<=Q(20,10**22)
    assert (exact<1)==(model<1)==row['strict_below_1']
    if key in controls:
        assert exact==controls[key]
    if key[1:]==(4,4):
        assert exact==Q(oracle[cap]['total_upper'])
    actual[key]=exact
assert set(actual)==set(expected) and len(actual)==75
phases=host['phase_placement_refinement_separate']
assert phases['distinct_phase_profiles']==109 and phases['labeled_partitions_enumerated']==4140
assert {int(k):v for k,v in phases['crossing_count_histogram'].items()}==dict(hist)
seen=set()
for row in phases['refinements']:
    cap=names[row['cap_name']]; b=row['b2431']; key=(cap,b)
    assert key not in seen and row['b221']==4
    seen.add(key)
    raw=oracle[cap]
    correction=Q(raw['beta_17'])/(17*(1-Q(raw['pure_union_cap'])))*Q(3,26)*Q(5,33)
    rawU=Q(raw['total_upper'])
    minK=next(k for k in range(21) if rawU-(k+4-b)*correction<1)
    assert row['first_excluded_K']==minK
    assert row['remaining_profiles_out_of_109']==sum(n for k,n in hist.items() if k<minK)
    assert Q(row['boundary_undecided_upper'])>=1>Q(row['boundary_excluded_upper'])
assert len(seen)==15
assert host['completion']['total_excluded']==sum(x<1 for x in actual.values())
summary={cap:{'excluded':sum(v<1 for (c,_,_),v in actual.items() if c==cap),
              'undecided':sorted((b,d) for (c,b,d),v in actual.items() if c==cap and v>=1)}
         for cap in names.values()}
print(json.dumps({'input':str(source),'sha256':sha256(source.read_bytes()).hexdigest(),
                  'count_bounds_verified':len(actual),'phase_thresholds_verified':len(seen),
                  'strict_all':sum(v<1 for v in actual.values()),'by_cap':summary},indent=2))
