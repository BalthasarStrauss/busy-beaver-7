(* BSIM7_16601.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16601) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66227052860 ops=22379501 p=12 *)
Lemma bsim_16601_00 : halts (TM_from_str "1RB1RD_1LC1RA_1LG1RD_0RA0LE_0RB1LF_0LD0LA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.
