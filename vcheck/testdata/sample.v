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
