module main

fn test_sample_proves() {
	s := check_file('vcheck/testdata/sample.v') or { panic('${err}') }
	// abs_like's assert is checked on both branches, add's once.
	assert s.checks == 3
	assert s.proved == 3
}
