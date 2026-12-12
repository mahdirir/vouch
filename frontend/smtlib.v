module frontend

import vouch.kernel

// Decl is one declared constant. width is 0 for Bool, n for (_ BitVec n).
pub struct Decl {
pub:
	name  string
	width int
}

// Script is the subset of an SMT-LIB2 script that Vouch understands today:
// boolean and bit-vector declarations and assertions.
pub struct Script {
pub:
	decls      []Decl
	assertions []kernel.Term
}

// atom_vars maps each boolean variable, and each bit of each bit-vector
// variable (LSB first, as "name#i"), to a propositional variable number.
pub fn (s Script) atom_vars() map[string]int {
	mut m := map[string]int{}
	mut next := 1
	for d in s.decls {
		if d.width == 0 {
			m[d.name] = next
			next++
		} else {
			for i in 0 .. d.width {
				m['${d.name}#${i}'] = next
				next++
			}
		}
	}
	return m
}

fn atom_name(s Sexp) !string {
	if s.is_list {
		return error('expected a symbol, got a list')
	}
	return s.val
}

// parse_sort returns the bit width of a sort: 0 for Bool, n for (_ BitVec n).
fn parse_sort(s Sexp) !int {
	if !s.is_list {
		if s.val == 'Bool' {
			return 0
		}
		return error('unsupported sort `${s.val}`')
	}
	if s.items.len != 3 {
		return error('unsupported sort')
	}
	head := atom_name(s.items[0])!
	kind := atom_name(s.items[1])!
	if head != '_' || kind != 'BitVec' {
		return error('unsupported sort')
	}
	width := atom_name(s.items[2])!.int()
	if width <= 0 {
		return error('bit-vector width must be positive')
	}
	return width
}

pub fn parse_script(text string) !Script {
	roots := parse_all(text)!
	mut decls := []Decl{}
	mut seen := map[string]bool{}
	mut assertions := []kernel.Term{}
	for s in roots {
		if !s.is_list {
			return error('expected a command, got `${s.val}`')
		}
		if s.items.len == 0 {
			continue
		}
		cmd := atom_name(s.items[0])!
		args := s.items[1..]
		match cmd {
			'declare-const' {
				if args.len != 2 {
					return error('declare-const expects 2 arguments')
				}
				name := atom_name(args[0])!
				width := parse_sort(args[1])!
				if name in seen {
					return error('duplicate declaration `${name}`')
				}
				seen[name] = true
				decls << Decl{
					name:  name
					width: width
				}
			}
			'declare-fun' {
				if args.len != 3 {
					return error('declare-fun expects 3 arguments')
				}
				name := atom_name(args[0])!
				if !args[1].is_list || args[1].items.len != 0 {
					return error('declare-fun with arguments is not supported yet')
				}
				width := parse_sort(args[2])!
				if name in seen {
					return error('duplicate declaration `${name}`')
				}
				seen[name] = true
				decls << Decl{
					name:  name
					width: width
				}
			}
			'assert' {
				if args.len != 1 {
					return error('assert expects 1 argument')
				}
				assertions << term_of(args[0], decls)!
			}
			'set-logic', 'set-option', 'set-info', 'check-sat', 'exit' {
				// accepted, no effect
			}
			else {
				return error('unsupported command `${cmd}`')
			}
		}
	}
	return Script{
		decls:      decls
		assertions: assertions
	}
}

fn bv_binary(text string) !kernel.Term {
	mut value := 0
	for i in 2 .. text.len {
		c := text[i..i + 1]
		value = value << 1
		if c == '1' {
			value++
		} else if c != '0' {
			return error('invalid binary literal `${text}`')
		}
	}
	return kernel.bv_const(value, text.len - 2)
}

fn bv_hex(text string) !kernel.Term {
	mut value := 0
	for i in 2 .. text.len {
		c := text[i..i + 1]
		digit := match c {
			'0' { 0 }
			'1' { 1 }
			'2' { 2 }
			'3' { 3 }
			'4' { 4 }
			'5' { 5 }
			'6' { 6 }
			'7' { 7 }
			'8' { 8 }
			'9' { 9 }
			'a', 'A' { 10 }
			'b', 'B' { 11 }
			'c', 'C' { 12 }
			'd', 'D' { 13 }
			'e', 'E' { 14 }
			'f', 'F' { 15 }
			else {
				return error('invalid hex literal `${text}`')
			}
		}
		value = (value << 4) | digit
	}
	return kernel.bv_const(value, (text.len - 2) * 4)
}

fn term_of(s Sexp, decls []Decl) !kernel.Term {
	if !s.is_list {
		if s.val == 'true' {
			return kernel.ttrue()
		}
		if s.val == 'false' {
			return kernel.tfalse()
		}
		if s.val.starts_with('#b') {
			return bv_binary(s.val)!
		}
		if s.val.starts_with('#x') {
			return bv_hex(s.val)!
		}
		for d in decls {
			if d.name == s.val {
				if d.width == 0 {
					return kernel.atom(s.val)
				}
				return kernel.bv_var(s.val, d.width)
			}
		}
		return kernel.atom(s.val)
	}
	if s.items.len == 0 {
		return error('empty term')
	}
	if s.items.len == 3 && !s.items[0].is_list && !s.items[1].is_list {
		h0 := atom_name(s.items[0])!
		if h0 == '_' && s.items[1].val.starts_with('bv') {
			value := s.items[1].val[2..].int()
			width := atom_name(s.items[2])!.int()
			return kernel.bv_const(value, width)
		}
	}
	if s.items[0].is_list {
		head := s.items[0]
		if head.items.len == 4 {
			op0 := atom_name(head.items[0])!
			op1 := atom_name(head.items[1])!
			if op0 == '_' && op1 == 'extract' {
				if s.items.len != 2 {
					return error('extract expects "((_ extract hi lo) term)"')
				}
				hi := atom_name(head.items[2])!.int()
				lo := atom_name(head.items[3])!.int()
				arg := term_of(s.items[1], decls)!
				return kernel.bv_extract(arg, hi, lo)
			}
		}
		return error('unsupported term head')
	}
	op := atom_name(s.items[0])!
	mut args := []kernel.Term{}
	for a in s.items[1..] {
		args << term_of(a, decls)!
	}
	match op {
		'not' {
			if args.len != 1 {
				return error('not expects 1 argument')
			}
			return kernel.neg(args[0])
		}
		'and' {
			return kernel.conj(args)
		}
		'or' {
			return kernel.disj(args)
		}
		'=>' {
			if args.len != 2 {
				return error('=> expects 2 arguments')
			}
			return kernel.impl(args[0], args[1])
		}
		'=' {
			if args.len != 2 {
				return error('= expects 2 arguments')
			}
			if kernel.is_bool(args[0]) && kernel.is_bool(args[1]) {
				return kernel.iff(args[0], args[1])
			}
			return kernel.bv_eq(args[0], args[1])
		}
		'ite' {
			if args.len != 3 {
				return error('ite expects 3 arguments')
			}
			if kernel.is_bool(args[1]) {
				return kernel.ite(args[0], args[1], args[2])
			}
			return kernel.bv_ite(args[0], args[1], args[2])
		}
		'bvnot' {
			if args.len != 1 {
				return error('bvnot expects 1 argument')
			}
			return kernel.bv_not(args[0])
		}
		'bvneg' {
			if args.len != 1 {
				return error('bvneg expects 1 argument')
			}
			return kernel.bv_neg(args[0])
		}
		'bvand', 'bvor', 'bvxor', 'bvadd', 'bvsub', 'concat', 'bvult', 'bvule', 'bvugt', 'bvuge' {
			if args.len != 2 {
				return error('${op} expects 2 arguments')
			}
			match op {
				'bvand' { return kernel.bv_and(args[0], args[1]) }
				'bvor' { return kernel.bv_or(args[0], args[1]) }
				'bvxor' { return kernel.bv_xor(args[0], args[1]) }
				'bvadd' { return kernel.bv_add(args[0], args[1]) }
				'bvsub' { return kernel.bv_sub(args[0], args[1]) }
				'concat' { return kernel.bv_concat(args[0], args[1]) }
				'bvult' { return kernel.bv_ult(args[0], args[1]) }
				'bvule' { return kernel.bv_ule(args[0], args[1]) }
				'bvugt' { return kernel.bv_ult(args[1], args[0]) }
				else { return kernel.bv_ule(args[1], args[0]) }
			}
		}
		else {
			return error('unsupported operator `${op}`')
		}
	}
}
