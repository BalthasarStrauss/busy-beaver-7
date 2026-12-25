(* BSIM7_935.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120666080140180 ops=28071435 p=8 *)
Lemma bsim_935_00 : halts (TM_from_str "1RB0RE_1RC---_0LD0RG_1LE1LD_1RA0RF_1RG0LA_0RD0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28071451). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70424724589430 ops=28194092 p=12 *)
Lemma bsim_935_01 : halts (TM_from_str "1RB0LA_0RC0RC_1RD1LA_0RE1RD_1LE1RF_1RA1LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28194108). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153470030519441 ops=28221815 p=12 *)
Lemma bsim_935_02 : halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_1RE0LG_1RF---_0RA0RC_0RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28221831). vm_cast_no_check (eq_refl (Some true)). Qed.
