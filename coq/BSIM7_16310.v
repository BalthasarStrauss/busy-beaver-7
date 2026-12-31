(* BSIM7_16310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131945393918 ops=21256573 p=9 *)
Lemma bsim_16310_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RA_0LG1LE_0LF---_0RG1RA_1LC1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21256589). vm_cast_no_check (eq_refl (Some true)). Qed.
