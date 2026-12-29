(* BSIM7_229.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=8598462604 ops=491090 p=10 *)
Lemma bsim_229_00 : ~ halts (TM_from_str "1RB0RG_1RC0RF_1LD1LE_1RE0LC_1RF0RD_1LE1RA_0RF---") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 491106). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=11153009469 ops=491091 p=12 *)
Lemma bsim_229_01 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 491107). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11153009470 ops=491091 p=12 *)
Lemma bsim_229_02 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 491107). vm_cast_no_check (eq_refl (Some true)). Qed.
