fn abs_like(a int) int {
	x := a
	if x < 0 {
		x = 0 - x
	}
	assert x >= 0
	return x
}

fn add(a int, b int) int {
	c := a + b
	assert c == a + b
	return c
}

fn sum_to(n int) int {
	mut s := 0
	mut i := 0
	assert s >= 0
	assert i >= 0
	for i < n {
		s = s + i
		i = i + 1
	}
	assert s >= 0
	return s
}

fn double(a int) int {
	return 2 * a
}

fn quad(a int) int {
	b := double(a)
	c := double(b)
	assert c == double(double(a))
	return c
}

fn triple(a int) int {
	return a + a + a
}

fn check_inline(a int) int {
	t := triple(a)
	assert t == 3 * a
	return t
}
