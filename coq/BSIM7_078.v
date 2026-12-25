(* BSIM7_078.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 78) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37342397011 ops=73726958 p=12 *)
Lemma bsim_078_00 : halts (TM_from_str "1RB---_0LC0RB_0RD1LD_1RE1LA_1LF0RC_1LC0LG_1LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73726974). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=195686847698 ops=73818358 p=12 *)
Lemma bsim_078_01 : halts (TM_from_str "1RB1LD_1RC1RA_1RD1RF_0LE0LA_1LB1LE_0RB0RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73818374). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=252875709264 ops=74130804 p=8 *)
Lemma bsim_078_02 : halts (TM_from_str "1RB0RF_1LC0RD_0LD0RD_1RA1LE_0LB---_1RG0LC_0RA1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 74130820). vm_cast_no_check (eq_refl (Some true)). Qed.
