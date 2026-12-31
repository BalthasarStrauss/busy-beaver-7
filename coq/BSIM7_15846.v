(* BSIM7_15846.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42426446226230 ops=20644773 p=12 *)
Lemma bsim_15846_00 : halts (TM_from_str "1RB1LF_1RC1RG_1LC1RD_0RA1LE_1RF0LE_0RC---_0RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20644789). vm_cast_no_check (eq_refl (Some true)). Qed.
