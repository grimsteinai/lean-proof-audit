import Stand.A
namespace Stand
theorem mid (a : Nat) : a / 0 = 0 := viaSimpSilent a
theorem main1 : (5 : Nat) / 0 = 0 := viaSimpList 5
theorem main2 (a : Nat) : a / 0 = 0 := by
  have h := viaRw a
  have _unused := viaTerm a
  exact mid a
theorem main3 (a : Nat) : a + 0 = a := listedButUnused a
end Stand
