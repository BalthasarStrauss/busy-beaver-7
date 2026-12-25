(* RRBA7_659.v — 19 machine-checked BB(7) RRBA proofs (shard 659) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_659_00 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LC_1LE1RF_0LB0LE_0RD0RA_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_01 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RA_0RE0LG_1LE1RC_1LG0RG_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_02 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LF1LD_1LE0RF_1LF1LG_0RA0LC_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_03 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RA1LD_0RE1LE_1RA0LF_1RC0LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RG_1RE0LE_1RA1LC_1RB---_1RD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_05 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RA0LD_0RD1LE_1LB0LC_0LG0RF_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_06 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LA0LE_0LA1LF_1LG1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_07 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RA0LB_1RE---_0LE0LF_0LG0RF_1LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_08 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LF1LA_1RC1RE_1LF0RE_1LB0RG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_09 : ~halts (TM_from_str "1RB1RD_0LB0LC_1LD1LE_1RA0RA_1LF0LC_1RC0LG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_10 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_0LE0RF_0RF1LA_0RG---_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_1LC0RB_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_12 : ~halts (TM_from_str "1RB0RD_1LC0LF_0LF0LD_1LE0LC_1RA0RG_1RD1RE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_13 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0RA_1LE0RB_1LA0LC_1RG0LB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_14 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0RA_1LE0RB_1LC1RG_1LA---_1RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_15 : ~halts (TM_from_str "1RB1LG_0LC0LG_---0RD_1RE0LB_0RF0RF_1RG1RF_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_16 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_1RA0RE_0LC0LD_0LD1LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_17 : ~halts (TM_from_str "1RB1LC_1LA0LA_1RD1LE_1RE1RC_0RF1RB_0LB1RG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_659_18 : ~halts (TM_from_str "1RB---_1LC0LE_0RF1LD_1RE0LC_1RF1RD_1RG1RB_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
