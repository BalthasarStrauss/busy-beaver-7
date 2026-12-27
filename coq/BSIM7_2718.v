(* BSIM7_2718.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2718) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46410286869 ops=26489371 p=12 *)
Lemma bsim_2718_00 : halts (TM_from_str "1RB1RE_0LC0RD_1RC1LB_0RA1RD_1LF0LD_1LG1LE_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26489387). vm_cast_no_check (eq_refl (Some true)). Qed.
