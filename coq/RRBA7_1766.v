(* RRBA7_1766.v — 30 machine-checked BB(7) RRBA proofs (shard 1766) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1766_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_1RF1RA_0RD1LA_---0RB_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RA_1LA1RF_0RA1LD_1RC0LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LB_1RE1RA_1LA0RA_1LE1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_0RD0RB_1LG1RB_0LA1LE_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_04 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD---_0LE1LE_0RA0RF_0RG0LB_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1LF_1RE---_1LB0RB_0RB1LG_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_06 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0LC_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_07 : ~halts (TM_from_str "1RB0LG_1RC1LD_0LD1RE_0LA1LB_---0RF_0RC0LF_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_08 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1RD_1LE0RC_1RE1LF_1LG0LA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_09 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LG0RD_0LF1LA_1LF0RE_1LD1LB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_0RE0LE_0RA1LG_1LA1LE_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1LE1LF_0RA0LA_0LE0LG_1RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_12 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD0RF_1LE0RG_1LB0LC_1RA1RF_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_13 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0LF_0LE1LB_1RE0RF_0LG0RF_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_14 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD1LG_0RF0LB_0LC0RD_1LE0RE_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_15 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RE_0RF0LC_0RB1LA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_16 : ~halts (TM_from_str "1RB1RE_0LC---_1RE1LD_1LC0LF_1LF1RA_1LC0LG_0RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_17 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LG1LD_1RA0LF_0RD0LA_0LE---_0LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_18 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LA1LD_1LE0LC_0LF---_1RA0RG_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_19 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LC0LD_0LE0LF_1RE0LF_1RG1LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_20 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LA0LD_1LE---_1LF0LE_0LC0RA_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_21 : ~halts (TM_from_str "1RB---_0RC1LD_0RD0RE_1LB1LG_1RF0LA_1LD0LF_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_22 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD0LG_1LE1RE_1RA0LC_1RD---_0RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_23 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LB_1LE1LC_0LF0RE_0RA1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_24 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1LD_0RD0RA_1LA1LG_1RB1RF_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_25 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_0LA0RB_0RF1LA_1RD1LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_26 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_1RF1RB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_27 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_1LA1LE_0LA0LF_1LG1LB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_28 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LD1LB_1LE0RG_1LF0RG_1LA1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1766_29 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RC_1LF0RE_0LA1LB_0LD1LE_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
