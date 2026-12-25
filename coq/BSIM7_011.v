(* BSIM7_011.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=183231787441852 ops=23731417 p=8 *)
Lemma bsim_011_00 : halts (TM_from_str "1RB0RF_1RC0LD_1LD1RA_0LG1LE_1RG1LB_1RA1RA_---1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23731433). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39000797547427 ops=23926451 p=12 *)
Lemma bsim_011_01 : halts (TM_from_str "1RB---_1RC0RA_0RD0LD_1LE1LF_0LF0RC_1RG1LE_1RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926467). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301610632993 ops=24246707 p=12 *)
Lemma bsim_011_02 : halts (TM_from_str "1RB0RC_1LC0LG_1RE1LD_0RA---_1LF0RC_0LB0RG_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.
