(* BSIM7_621.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 621) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=265367656352 ops=68860458 p=12 *)
Lemma bsim_621_00 : halts (TM_from_str "1RB1RF_1RC1RG_1RD0RF_1LE1LF_1LA0LD_1LD0RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68860474). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=582651158498 ops=69466231 p=12 *)
Lemma bsim_621_01 : halts (TM_from_str "1RB1LC_0RC1RG_1LD0LA_1RE0RB_---1RF_1LA1LF_1LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69466247). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=171236402546 ops=69715923 p=12 *)
Lemma bsim_621_02 : ~ halts (TM_from_str "1RB1LF_1RC1RA_1LD1RE_0RC1LD_0RG1RB_1LB0LA_---0RA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 69715939). vm_cast_no_check (eq_refl (Some false)). Qed.
