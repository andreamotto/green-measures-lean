import Green

-- The statements and definitions are part of the recorded audit.
#print Green.steps
#print Green.visits
#print Green.Dom
#print Green.Isotropic
#print Green.radiusPower
#print Green.moment
#print Green.law
#print Green.Admissible
#print Green.Increased
#print Green.MoreVisits
#print Green.annulus
#print Green.Profile
#print Green.newton
#print Green.defect
#print Green.gap
#print Green.student
#print Green.RapidEnvelope
#print Green.deficit
#print Green.probe
#check Green.sharp_threshold
#check Green.green_domination
#check Green.subcritical
#check Green.newton_shell
#check Green.green_potential
#check Green.segment_le
#check Green.uniform_perturbation
#check Green.opposite_shells
#check Green.mean_force_crossing
#check Green.second_moment_domination
#check Green.endpoint_equality

#check Green.subcritical_tilts
#print Green.area
#print Green.pot
#print Manuscript.Space
#print Manuscript.positions
#print Manuscript.H
#print Manuscript.M
#print Manuscript.StepLaw
#print Manuscript.Orders
#print Manuscript.increment
#print Manuscript.Gains
#print Manuscript.cNewton
#print Manuscript.Endpoint
#print Manuscript.mixture
#print Manuscript.MoreOnShell
#print Manuscript.VisitDensity
#check Manuscript.same_H
#check Manuscript.finite_iff
#check Manuscript.same_M
#check Manuscript.order_iff
#check Manuscript.same_increment
#check Manuscript.theorem_1_i
#check Manuscript.theorem_1_ii
#check Manuscript.normalization_positive
#check Manuscript.shell_defect
#check Manuscript.lemma_2
#check Manuscript.mixture_density
#check Manuscript.lemma_3
#check Manuscript.corollary_4_shells
#check Manuscript.corollary_4_derivatives
#check Manuscript.proposition_5
#check Manuscript.proposition_5_equality
#check Manuscript.threshold

-- Replay.lean separately checks the union of dependencies of all replayed declarations.
#print axioms Green.sharp_threshold
#print axioms Green.subcritical
#print axioms Green.green_potential
#print axioms Green.uniform_perturbation
#print axioms Green.opposite_shells
#print axioms Green.mean_force_crossing
#print axioms Green.second_moment_domination
#print axioms Green.endpoint_equality

#print axioms Manuscript.theorem_1_i
#print axioms Manuscript.theorem_1_ii
#print axioms Manuscript.lemma_2
#print axioms Manuscript.lemma_3
#print axioms Manuscript.corollary_4_shells
#print axioms Manuscript.corollary_4_derivatives
#print axioms Manuscript.proposition_5
#print axioms Manuscript.proposition_5_equality
#print axioms Manuscript.threshold
