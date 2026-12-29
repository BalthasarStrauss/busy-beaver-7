(* BSIM7_12112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31675650111346 ops=23896054 p=12 *)
Lemma bsim_12112_00 : halts (TM_from_str "1RB1LG_0LC---_1LE1RD_1RE0RC_1RF1RA_1RC0RF_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23896070). vm_cast_no_check (eq_refl (Some true)). Qed.
