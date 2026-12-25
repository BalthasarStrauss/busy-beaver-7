(* RRBA7_381.v — 10 machine-checked BB(7) RRBA proofs (shard 381) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_381_00 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RG_0RF1LE_0RA1LA_1RD0LE_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_381_01 : ~halts (TM_from_str "1RB1LG_1LC1LE_---0LD_1RE0RD_0RE0RF_1LA1RF_1LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_381_02 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LE_1RA0RC_0LG1LB_0LA1RD_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_381_03 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0LD_0LE1RC_1RA1LB_1RG0RD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_381_04 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RA1LD_1LE---_1RF0LG_0LB0RB_0RF0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_381_05 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1RE0LG_0RF---_0RB1LC_0RD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_381_06 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RG1LD_1RA0LF_0RD0LC_0LE0LB_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_381_07 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LD0RB_1RA0LE_0RA1RB_1LC1RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_381_08 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RD_0RF1LF_0LG1LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_381_09 : ~halts (TM_from_str "1RB1RF_1LC1LE_1LE0LD_1LB1LF_1RA0LG_1LD0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
