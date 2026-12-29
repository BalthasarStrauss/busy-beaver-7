(* BSIM7_180.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13452506156 ops=480866 p=12 *)
Lemma bsim_180_00 : halts (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_0RB0RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 480882). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13452506154 ops=480866 p=12 *)
Lemma bsim_180_01 : halts (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_0RB0RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 480882). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13452506156 ops=480866 p=12 *)
Lemma bsim_180_02 : halts (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_0RB1RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 480882). vm_cast_no_check (eq_refl (Some true)). Qed.
