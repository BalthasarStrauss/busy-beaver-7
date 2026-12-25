(* BSIM7_972.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64683893565957 ops=28777097 p=12 *)
Lemma bsim_972_00 : halts (TM_from_str "1RB0LA_1LC1RD_1RG1LA_0RE1LE_1RF0LF_1RA0RB_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28777113). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=78544817310630 ops=28897079 p=12 *)
Lemma bsim_972_01 : halts (TM_from_str "1RB0LG_1LC0LA_0LD1LB_1RE---_0RE0RF_1RA0RA_1LC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28897095). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35032598001405 ops=29072768 p=12 *)
Lemma bsim_972_02 : halts (TM_from_str "1RB1RA_1RC0RA_1LD0LA_---1LE_0RC1LF_1LG0LF_0RD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29072784). vm_cast_no_check (eq_refl (Some true)). Qed.
