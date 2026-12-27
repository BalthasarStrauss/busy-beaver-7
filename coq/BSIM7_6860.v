(* BSIM7_6860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=602603857016 ops=28451542 p=8 *)
Lemma bsim_6860_00 : halts (TM_from_str "1RB1LC_1LA1RD_1RB0LC_1RE1LD_1LC0RF_1RG0RB_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28451558). vm_cast_no_check (eq_refl (Some true)). Qed.
