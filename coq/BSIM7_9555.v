(* BSIM7_9555.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=646512983945989 ops=42664123 p=10 *)
Lemma bsim_9555_00 : halts (TM_from_str "1RB1RF_0LC0RC_0LE0RD_0LE---_1LF0RG_1RE0LB_1RA1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42664139). vm_cast_no_check (eq_refl (Some true)). Qed.
