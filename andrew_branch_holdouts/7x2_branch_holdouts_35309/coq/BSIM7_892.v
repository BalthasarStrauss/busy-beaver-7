(* BSIM7_892.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 892) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153904597790 ops=1547612 p=12 *)
Lemma bsim_892_00 : halts (TM_from_str "1RB0RC_1LA1RB_1RF1RD_1LE1RA_0LC0LE_1RB1RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597792 ops=1547612 p=12 *)
Lemma bsim_892_01 : halts (TM_from_str "1RB0RC_1LA1RB_1RF1RD_1LE1RA_0LC0LE_1RB1RG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597800 ops=1547612 p=12 *)
Lemma bsim_892_02 : halts (TM_from_str "1RB0RC_1LA1RB_1RF1RD_1LE1RA_0LC0LE_1RB1RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.
