-- Asked of Lean on 21 December 2026: which declaration does a written name mean?
-- Each example either compiles or fails; Lean's messages are the answer. (Response 151; MIT License; Grimm Oracular Δαίμων.)
import Lean
def foo : Nat := 1
namespace A
def foo : String := "a"
namespace B
def foo : Bool := true
example : Bool := foo        -- T1 innermost
example : String := foo      -- T2 outer level of the chain: works only if every level is a candidate
example : Nat := foo         -- T3 root: works only if the root is a candidate beside the chain
end B
end A
namespace C
def bar : Nat := 2
def baz : Nat := 5
end C
namespace D
def bar : String := "d"
end D
def baz : String := "root"
section
open C D
example : Nat := bar         -- T4 two opened namespaces: chosen by type?
example : String := bar      -- T5
example : Nat := baz         -- T6 opened C.baz beside root baz
example : String := baz      -- T7
end
namespace E
def bar : Bool := false
section
open C
example : Bool := bar        -- T8 chain E.bar
example : Nat := bar         -- T9 opened C.bar while the chain has E.bar: works only if opens are candidates beside the chain
end
end E
namespace H
theorem same (h : 1 = 1) : True := trivial
end H
namespace K
theorem same (h : 2 = 2) : True := trivial
end K
section
open H K
example : True := same (rfl : 1 = 1)   -- T10 two opened lemmas of one name, told apart by type
example : True := same (rfl : 2 = 2)   -- T11
end
