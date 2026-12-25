(* BSIM7_706.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61200064321884 ops=34624166 p=12 *)
Lemma bsim_706_00 : halts (TM_from_str "1RB1LG_1LC0RC_0RD0LD_0LE0LD_1RF0LA_0RA---_1RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34624182). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51545914057 ops=34624300 p=11 *)
Lemma bsim_706_01 : halts (TM_from_str "1RB0RC_1LC1LG_0LD1RA_1RC1LE_1LF1LD_0RB1RF_1RD---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 34624316). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=71786493652888 ops=34637009 p=12 *)
Lemma bsim_706_02 : halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0RA1LE_0LD0LE_0RG1LB_1LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34637025). vm_cast_no_check (eq_refl (Some true)). Qed.
