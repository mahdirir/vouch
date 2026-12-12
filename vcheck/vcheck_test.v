module main

fn test_sample_proves() {
	s := check_file('vcheck/testdata/sample.v') or { panic('${err}') }
	// abs_like: 2 paths. add: 1. sum_to: 2 invariants before the loop,
	// 2 re-checked in the body, 1 after the loop. quad: 1 (calls are UFs).
	// check_inline: 1, proved because triple is inlined.
	assert s.checks == 10
	assert s.proved == 10
}
