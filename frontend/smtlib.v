module frontend

import vouch.kernel

// Script is the subset of an SMT-LIB2 script that Vouch understands today:
// boolean declarations and assertions.
pub struct Script {
pub:
	atoms      []string
	assertions []kernel.Term
}

pub fn (s Script) atom_vars() map[string]int {
	mut m := map[string]int{}
	for i, a in s.atoms {
		m[a] = i + 1
	}
	return m
}

fn atom_name(s Sexp) !string {
	if s.is_list {
		return error('expected a symbol, got a list')
	}
	return s.val
}

pub fn parse_script(text string) !Script {
	roots := parse_all(text)!
	mut atoms := []string{}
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
				sort := atom_name(args[1])!
				if sort != 'Bool' {
					return error('unsupported sort `${sort}`')
				}
				if name in seen {
					return error('duplicate declaration `${name}`')
				}
				seen[name] = true
				atoms << name
			}
			'declare-fun' {
				if args.len != 3 {
					return error('declare-fun expects 3 arguments')
				}
				name := atom_name(args[0])!
				if !args[1].is_list || args[1].items.len != 0 {
					return error('declare-fun with arguments is not supported yet')
				}
				sort := atom_name(args[2])!
				if sort != 'Bool' {
					return error('unsupported sort `${sort}`')
				}
				if name in seen {
					return error('duplicate declaration `${name}`')
				}
				seen[name] = true
				atoms << name
			}
			'assert' {
				if args.len != 1 {
					return error('assert expects 1 argument')
				}
				assertions << term_of(args[0])!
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
		atoms:      atoms
		assertions: assertions
	}
}

fn term_of(s Sexp) !kernel.Term {
	if !s.is_list {
		if s.val == 'true' {
			return kernel.ttrue()
		}
		if s.val == 'false' {
			return kernel.tfalse()
		}
		return kernel.atom(s.val)
	}
	if s.items.len == 0 {
		return error('empty term')
	}
	op := atom_name(s.items[0])!
	mut args := []kernel.Term{}
	for a in s.items[1..] {
		args << term_of(a)!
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
			return kernel.iff(args[0], args[1])
		}
		'ite' {
			if args.len != 3 {
				return error('ite expects 3 arguments')
			}
			return kernel.ite(args[0], args[1], args[2])
		}
		else {
			return error('unsupported operator `${op}`')
		}
	}
}
