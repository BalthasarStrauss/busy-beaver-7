(* BSIM7_956.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 956) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123129187597 ops=1707761 p=12 *)
Lemma bsim_956_00 : halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_0RE1RB_1RF---_0RA1RD_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1707777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123129187583 ops=1707761 p=12 *)
Lemma bsim_956_01 : halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_0RE1RB_1RF---_0RA1RD_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1707777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=79455706977 ops=1707839 p=12 *)
Lemma bsim_956_02 : halts (TM_from_str "1RB---_1RC0LC_1LD1RG_1LB0LE_0LA0LF_1RG0RF_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1707855). vm_cast_no_check (eq_refl (Some true)). Qed.
