(* RRBA7_667.v — 21 machine-checked BB(7) RRBA proofs (shard 667) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_667_00 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD---_1LE1LD_1LF0LE_0RF0RB_1LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LA_0RB1LA_1RB---_1LG0LD_0RC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_02 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LD0RG_1LE0LA_1LB1LF_1LG---_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_03 : ~halts (TM_from_str "1RB1LF_1LC1LG_1LD0RC_1RE0LA_1LB1RC_0LD0LF_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_04 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LC1LD_1LA0LB_0RB1RD_---0LG_1LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_05 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0LF_1LC0LE_0RC1LC_0RG1LF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_06 : ~halts (TM_from_str "1RB1RD_1RC1LC_0LD0RA_0LF0RE_1LF1LB_1LB1LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_07 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RA0LD_0RE1LE_1RA0LF_1LG1RD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_08 : ~halts (TM_from_str "1RB---_1LC0RC_1LE1LD_0LB0RG_0RE0RF_0RA1RG_1RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RG1LD_1LE1RD_1LF1LG_1LB---_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA1RD_1LG0RE_1RF1RA_0LG0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_11 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD1RD_1RB0LE_1LA0LF_0RA0RG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_12 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LD0LC_0LE---_0RF1LG_0RG1RB_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD1LE_0RE0RA_0LF0LB_1RA1LG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RB0LD_1LE1LF_1LB---_0LG1LA_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_15 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1LA1LE_0LB0LF_0RC0LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_16 : ~halts (TM_from_str "1RB1RC_1LA---_0RG1LD_0RA1LE_1RF0LC_1RA1RG_1LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_17 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LB1RA_0RF1LE_0LA0LA_1RG---_0RB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_18 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LB0RE_1RF1RB_1LA0LC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_19 : ~halts (TM_from_str "1RB0LG_1LC1RG_---0LD_1LE1LG_1RF1LA_0LB1RG_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_667_20 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD---_1LE0RA_0RC1LF_1RA0LE_0LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
