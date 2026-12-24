import Outside.Rules
namespace Stand
theorem viaRw (a : Nat) : a / 0 + 0 = 0 := by rw [Nat.div_zero]
theorem viaSimpList (a : Nat) : a / 0 = 0 := by simp only [Nat.div_zero]
theorem viaSimpSilent (a : Nat) : a / 0 = 0 := by simp
theorem listedButUnused (a : Nat) : a + 0 = a := by simp only [Nat.add_zero, Nat.div_zero]
theorem viaTerm (a : Nat) : a / 0 = 0 := Fake.div_zero a
theorem clean (a : Nat) : a + 0 = a := rfl
theorem notReached (a : Nat) : a / 0 = 0 := Nat.div_zero a
end Stand
