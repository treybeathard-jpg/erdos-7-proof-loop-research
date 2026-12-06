"""Crosscheck the hosted 221/2431 count sweep against exact undistorted marginals."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import runpy

def main():
    p = argparse.ArgumentParser()
    p.add_argument('hosted',type=Path)
    args=p.parse_args()
    payload=json.loads(args.hosted.read_text(encoding="utf-8-sig"))
    projected=runpy.run_path(str(Path(__file__).with_name('independent-221-classification.py')))
    assert payload['system']=='Linux'
    assert payload['rolling_prefix']==16000 and payload['scalar_limit']==300000
    caps = {'three_bare_17':'ordinary','at_most_three_effective_289':'square','no_new_4913':'cube'}
    assert len(payload['cases'])==len(caps)
    results={}
    for cap in payload['cases']:
        key=caps[cap['case']]
        assert key not in results and cap['raw_no_deletion_match']
        expected={(r['n221'],r['n2431']):r for r in projected['profile'](key,projected[key])}
        observed={}
        for row in cap['rows']:
            pair=(row['effective_221_cap'],row['effective_2431_cap'])
            assert pair not in observed
            exact=Fraction(row['directed_total'])
            expectation=Fraction(expected[pair]['linear_estimate'])
            assert (exact<1) == expected[pair]['below_one'] == row['strict']
            assert abs(exact-expectation)<=Fraction(20,10**22)
            observed[pair]=exact
        assert set(observed)==set(expected) and len(observed)==25
        assert cap['negative_control']['wrong_trigger_is_strictly_smaller']
        results[key] = {'excluded':sum(v<1 for v in observed.values()), 'undecided':[list(pair) for pair,v in sorted(observed.items()) if v>=1], 'b221_three_b2431_four':str(observed[3,4])}
    assert set(results)==set(caps.values())
    print(json.dumps({'file':str(args.hosted.resolve()),'hosted_sha256':sha256(args.hosted.read_bytes()).hexdigest(),'all_75_exact_decisions_match':True,'cases':results},indent=2))

if __name__=='__main__': main()
