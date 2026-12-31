(* BSIM7_16623.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16623) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60383332448366 ops=22502602 p=10 *)
Lemma bsim_16623_00 : halts (TM_from_str "1RB1LC_0RC0RB_0LD1LA_1RE1LA_1LF0LG_1RA0LE_0LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22502618). vm_cast_no_check (eq_refl (Some true)). Qed.
