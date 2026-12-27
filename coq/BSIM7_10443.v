(* BSIM7_10443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=287664655681121 ops=44538664 p=10 *)
Lemma bsim_10443_00 : halts (TM_from_str "1RB1RA_1LC0RE_1LA0LD_0RB0LC_1RF0RD_0RB1RG_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44538680). vm_cast_no_check (eq_refl (Some true)). Qed.
