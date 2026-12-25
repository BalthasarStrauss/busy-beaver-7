(* BSIM7_022.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 22) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31206664270821 ops=29440561 p=12 *)
Lemma bsim_022_00 : halts (TM_from_str "1RB1RA_1LC0LE_0LF0LD_1RE1LE_1LB1RG_1RC0RA_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29440577). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61064769692 ops=29825406 p=12 *)
Lemma bsim_022_01 : halts (TM_from_str "1RB1LE_1RC0RE_1RD0LB_1RE1RC_1LF0RC_0LC1LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29825422). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=60073902156 ops=30032404 p=12 *)
Lemma bsim_022_02 : ~ halts (TM_from_str "1RB---_0RC0RF_1LD0RF_0LE0LD_1LB1RE_1RA1RG_1RG1RC") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 30032420). vm_cast_no_check (eq_refl (Some false)). Qed.
