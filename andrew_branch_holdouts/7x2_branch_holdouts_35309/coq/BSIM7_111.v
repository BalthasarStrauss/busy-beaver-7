(* BSIM7_111.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17245602033 ops=444387 p=12 *)
Lemma bsim_111_00 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_0RG1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 444403). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10760584687 ops=446921 p=12 *)
Lemma bsim_111_01 : halts (TM_from_str "1RB---_0RC1LA_1LD0RB_0RE1RD_1LF1RC_0LG0LF_1RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 446937). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13372885805 ops=447531 p=12 *)
Lemma bsim_111_02 : halts (TM_from_str "1RB0RD_1RC0RE_1RD1RG_1LB0LD_1RF1LF_1LD---_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447547). vm_cast_no_check (eq_refl (Some true)). Qed.
