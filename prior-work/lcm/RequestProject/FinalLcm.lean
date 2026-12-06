module

public import RequestProject.LcmComplete
public import RequestProject.LcmData.All

@[expose] public section
namespace SchroederCovering

theorem oddCoverLcm_holds : oddCoverLcmStatement :=
  Capped.Lcm.oddCoverLcm_of_certificates
    (Capped.Lcm.consecutiveCertificates_of_enumeration Capped.Lcm.Checker.coveredCerts
      Capped.Lcm.Checker.coveredCerts_checked Capped.Lcm.Checker.coveredCerts_coverage)

#print axioms SchroederCovering.oddCoverLcm_holds

end SchroederCovering
