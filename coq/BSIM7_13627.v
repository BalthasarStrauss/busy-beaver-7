(* BSIM7_13627.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31511491651 ops=22231570 p=12 *)
Lemma bsim_13627_00 : halts (TM_from_str "1RB0RF_1RC1RA_1LD1LE_---0LE_1LC1RF_0LG1RC_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22231586). vm_cast_no_check (eq_refl (Some true)). Qed.
