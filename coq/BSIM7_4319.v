(* BSIM7_4319.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4319) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54117731802 ops=26148454 p=12 *)
Lemma bsim_4319_00 : halts (TM_from_str "1RB1RA_1RC1RF_1LD1LG_0RA0LE_---0LF_1LC1RC_1LC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26148470). vm_cast_no_check (eq_refl (Some true)). Qed.
