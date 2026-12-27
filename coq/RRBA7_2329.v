(* RRBA7_2329.v — 30 machine-checked BB(7) RRBA proofs (shard 2329) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2329_00 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0RA_1LE1LB_0LA1LG_0LE1RC_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_01 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0LE_0LC0RA_1LA1LB_1LD1LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_02 : ~halts (TM_from_str "1RB---_0LC1RD_1LF1LA_1LE0RB_1LC1LD_0LG0LE_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_03 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE0LF_1LG0RB_1LG1RA_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_04 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD0RG_1LE0LF_1LA---_0RB0RD_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_05 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1RA_0LA0LA_0RF1LD_1RG---_0RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_06 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LG_1RE0RA_1LF1RC_0RA0LC_1RC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_07 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LG_1RE0RE_1LF1RC_0RA0LC_1RC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA1RD_---0RC_1LA1RA_1LE0LG_0RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_0LE---_1LF1RG_0RE1LA_0LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_1LE---_0RA1RA_0LF1LG_0RC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RG_0LE0RB_1LA1LB_0RC1LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD---_1LE0RG_0RB1LA_0RC1LE_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_13 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LA1LD_1RA0LG_0RF1RD_1LB1LC_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LD_1LE1LB_1LA---_1LB0RG_1RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_15 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG0RE_0LB0LF_1RA---_0RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_16 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LD1LA_0LG1RE_0LF0LB_0LA1LF_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_17 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA1LF_0LA0LE_1LG0RA_1LD---_0LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_18 : ~halts (TM_from_str "1RB1RB_1LC1RD_1LD1LB_0LE0LF_0RF1LG_1RA0RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_19 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD0LF_1LE1RE_1RA0LC_0RA0RC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_20 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0LD_1RE0LF_1RA0LC_1LE1LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_21 : ~halts (TM_from_str "1RB---_1LC1RF_0RF0LD_1LE1LF_1LC1LA_1LD0RG_0LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_22 : ~halts (TM_from_str "1RB---_1LC1RG_0RB1LD_1RE0LG_1RA1RF_1LD1RD_0RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_23 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD1RA_0RE0RG_1LF1LA_0LB0RC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_24 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD1LE_1LA1LD_0RF0RD_---1RE_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_25 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LA_1LG0LE_1LC1LF_1LE0RB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_26 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LB_0RA0LF_0LC1LD_1RA1LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_27 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD1RF_0RC0LE_1RA0LF_0RG1LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_28 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LD_0RD1RE_1RA1LF_0RC0LA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2329_29 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RG_1LA1LA_0RF1LA_1RF0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
