module frontend

// Sexp is a minimal S-expression tree: either an atom or a list of children.
pub struct Sexp {
pub:
	is_list bool
	val     string
pub mut:
	items []Sexp
}

pub fn parse_all(text string) ![]Sexp {
	tokens := tokenize(text)!
	mut roots := []Sexp{}
	mut stack := []Sexp{}
	for tok in tokens {
		if tok == '(' {
			stack << Sexp{
				is_list: true
				val:     ''
				items:   []Sexp{}
			}
		} else if tok == ')' {
			if stack.len == 0 {
				return error('unbalanced )')
			}
			node := stack.pop()
			if stack.len == 0 {
				roots << node
			} else {
				mut parent := stack.pop()
				parent.items << node
				stack << parent
			}
		} else {
			leaf := Sexp{
				is_list: false
				val:     tok
				items:   []Sexp{}
			}
			if stack.len == 0 {
				roots << leaf
			} else {
				mut parent := stack.pop()
				parent.items << leaf
				stack << parent
			}
		}
	}
	if stack.len > 0 {
		return error('unbalanced (')
	}
	return roots
}

fn tokenize(text string) ![]string {
	mut tokens := []string{}
	mut i := 0
	for i < text.len {
		ch := text[i..i + 1]
		if ch in [' ', '\t', '\n', '\r'] {
			i++
			continue
		}
		if ch == ';' {
			for i < text.len && text[i..i + 1] != '\n' {
				i++
			}
			continue
		}
		if ch == '(' || ch == ')' {
			tokens << ch
			i++
			continue
		}
		if ch == '"' {
			mut j := i + 1
			for j < text.len && text[j..j + 1] != '"' {
				j++
			}
			if j >= text.len {
				return error('unterminated string')
			}
			tokens << text[i + 1..j]
			i = j + 1
			continue
		}
		if ch == '|' {
			mut j := i + 1
			for j < text.len && text[j..j + 1] != '|' {
				j++
			}
			if j >= text.len {
				return error('unterminated quoted symbol')
			}
			tokens << text[i + 1..j]
			i = j + 1
			continue
		}
		mut j := i
		for j < text.len {
			d := text[j..j + 1]
			if d in [' ', '\t', '\n', '\r', '(', ')', ';'] {
				break
			}
			j++
		}
		tokens << text[i..j]
		i = j
	}
	return tokens
}
