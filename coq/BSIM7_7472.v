(* BSIM7_7472.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173353501833113 ops=22859248 p=9 *)
Lemma bsim_7472_00 : halts (TM_from_str "1RB1RC_0LA0LC_0LD1LC_1RE0LE_0RF1LF_1LG0RC_1LA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22859264). vm_cast_no_check (eq_refl (Some true)). Qed.
