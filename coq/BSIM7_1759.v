(* BSIM7_1759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35499701019 ops=25940284 p=6 *)
Lemma bsim_1759_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE---_1LA0LF_1LE1LG_1LE0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25940300). vm_cast_no_check (eq_refl (Some true)). Qed.
