module main

fn test_sample_proves() {
	s := check_file('vcheck/testdata/sample.v') or { panic('${err}') }
	assert s.checks == 1
	assert s.proved == 1
}
