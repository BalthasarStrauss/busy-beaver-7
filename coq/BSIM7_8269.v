(* BSIM7_8269.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8269) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7204685033428 ops=38742257 p=8 *)
Lemma bsim_8269_00 : halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_0RA0LE_1LF1LG_0RF0LB_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38742273). vm_cast_no_check (eq_refl (Some true)). Qed.
