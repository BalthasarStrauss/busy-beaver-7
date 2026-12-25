(* RRBA7_532.v — 12 machine-checked BB(7) RRBA proofs (shard 532) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_532_00 : ~halts (TM_from_str "1RB0LE_1LC1RD_---1LD_1LA0RD_0LG1LF_0LA0LA_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_532_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE1LC_1LG1RA_---0LD_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_532_02 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RC_0LA1LF_1LB0RB_1RA0LD_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_532_03 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD1LE_0LA0LC_0RF0LF_1LG1RF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_532_04 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RE1LD_1LE---_0LF0RA_1LB0RB_1RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_532_05 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LB1RC_1LE0LG_---1LF_0RF1LC_0LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_532_06 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LE0LF_---0LA_1RD1LG_1RB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_532_07 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LG0LE_0RA0RF_1LC---_1RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_532_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1LE1LG_1LB---_1LA0RF_1LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_532_09 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LF1LD_1RB0LE_0LC1RB_0RF0RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_532_10 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LB_1RE0RE_0RF0LF_1LG1RF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_532_11 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LE1RD_0RA0RB_1RA0LF_0RA0LD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
