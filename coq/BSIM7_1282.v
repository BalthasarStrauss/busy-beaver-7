(* BSIM7_1282.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69233523621986 ops=20629919 p=8 *)
Lemma bsim_1282_00 : halts (TM_from_str "1RB0LF_1LC0RE_0LD1LB_1LA0LG_0RA0LB_1RE---_1LD1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20629935). vm_cast_no_check (eq_refl (Some true)). Qed.
