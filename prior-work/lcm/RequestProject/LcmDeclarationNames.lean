module
public import RequestProject.FinalLcm
public import RequestProject.LcmData.Sample

set_option pp.fullNames true
set_option pp.privateNames true
#print prefix +internals -showTypes SchroederCovering.Capped.Lcm
#print prefix +internals -showTypes _private.RequestProject
#print axioms SchroederCovering.oddCoverLcmStatement
#print axioms SchroederCovering.oddCoverLcm_holds
