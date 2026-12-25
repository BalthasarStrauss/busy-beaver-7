(* BSIM7_614.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 614) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=237146087944 ops=64989633 p=12 *)
Lemma bsim_614_00 : halts (TM_from_str "1RB1LB_1LC1RD_1LA1LC_1RG1RE_1RA0LF_1RA1LE_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 64989649). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=158160149366 ops=65000952 p=12 *)
Lemma bsim_614_01 : halts (TM_from_str "1RB0LB_1LC1RB_---1LD_1LE0RF_1LA1LD_1LG1RD_1LG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65000968). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=316079447231 ops=65000952 p=12 *)
Lemma bsim_614_02 : halts (TM_from_str "1RB1LB_1LC0RC_1RD1LC_---1RE_1RA0LF_1RG1LE_1RG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65000968). vm_cast_no_check (eq_refl (Some true)). Qed.
