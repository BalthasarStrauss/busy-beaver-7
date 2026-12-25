(* BSIM7_181.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24519069858820 ops=46613954 p=8 *)
Lemma bsim_181_00 : halts (TM_from_str "1RB1LF_1LC0LF_1RD1RC_1LE0RC_---1RA_0LG1LB_1RG1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46613970). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=598056709847 ops=48018738 p=12 *)
Lemma bsim_181_01 : halts (TM_from_str "1RB0LG_0LC0RE_1LA1RD_0LB0RB_1RF---_0RB1LG_0LD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018754). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=683488317499 ops=48018738 p=12 *)
Lemma bsim_181_02 : halts (TM_from_str "1RB0RE_1LC1RE_1LD0RC_1RA0LF_1LC0RC_0LG---_0LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018754). vm_cast_no_check (eq_refl (Some true)). Qed.
