(* BSIM7_11817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59014342450 ops=26422078 p=12 *)
Lemma bsim_11817_00 : halts (TM_from_str "1RB0LG_0LC0RD_1LA1LB_0RE0RC_1RC0RF_1RC1LA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26422094). vm_cast_no_check (eq_refl (Some true)). Qed.
