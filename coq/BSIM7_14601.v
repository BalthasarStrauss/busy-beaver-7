(* BSIM7_14601.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14601) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39414250859470 ops=24134336 p=12 *)
Lemma bsim_14601_00 : halts (TM_from_str "1RB0LG_0RC1LB_1LD0LE_1RE0RD_1LF0RD_1RD1LA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134352). vm_cast_no_check (eq_refl (Some true)). Qed.
