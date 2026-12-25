(* BSIM7_538.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 538) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68871642733 ops=28066152 p=12 *)
Lemma bsim_538_00 : halts (TM_from_str "1RB1RB_0LC1LB_1LF1LD_1RE0RB_1LE1RD_1RG1LA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28066168). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68871635429 ops=28066152 p=12 *)
Lemma bsim_538_01 : halts (TM_from_str "1RB1RB_0LC1LB_1LF1LD_1RE0RB_1LF1RD_1RG1LA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28066168). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68941307645 ops=28167928 p=12 *)
Lemma bsim_538_02 : halts (TM_from_str "1RB0RC_0RC1RA_0LD1LC_1LE1LA_1RG1RF_1LD1LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28167944). vm_cast_no_check (eq_refl (Some true)). Qed.
