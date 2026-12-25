(* RRBA7_1507.v — 30 machine-checked BB(7) RRBA proofs (shard 1507) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1507_00 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RA0LD_0LB0LE_1RB1RF_0LD0RG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_01 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_0RB1LE_0RF1LF_1LA0LA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_02 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0RE_1LE0LD_1LA1RA_---0LG_0RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_03 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RG0LD_0RE1LF_1RD0LC_1LB0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_04 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_1LC0RB_1RB0LF_0RC1LG_0LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_05 : ~halts (TM_from_str "1RB---_1LC1RE_0RB0LD_1RA0LC_1RF0RA_1RG0RD_1LD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_06 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RE_1LG1LC_1LF1RC_0RB0LD_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_07 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD1LC_1LE1LF_1LF---_0RB1LA_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_08 : ~halts (TM_from_str "1RB0LE_0LC1LF_1LA1RD_1LE0RB_1LF1LD_0RC1LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_09 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1LC_1LD0LA_0LG1LF_0LB0LA_0RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_10 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_1LA0LE_0LC0RA_1RG---_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_11 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RB1LD_0RE1LF_0RA1LE_0LG1LC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_12 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LD1RC_0RB1LE_0LA0LD_0RB1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_13 : ~halts (TM_from_str "1RB0RB_1LC1LF_1LB0LD_0LE---_0LF0RA_0RF1LG_1RE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_14 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RC_0LA1LG_0LF1LD_0RB---_0LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_15 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RC_1LE0LC_0LG1LA_1LC0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_16 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RE1LD_0RB0LG_1LG1LF_---0LE_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_17 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD0RA_0LG1LE_1RG0LF_1RB1LC_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_18 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RF0RE_0LF0RA_1RE1LC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_19 : ~halts (TM_from_str "1RB1RC_1RC0RB_0LD1RA_0RA0LE_1LG1LF_1LE1LD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_20 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD0RA_1LB0LE_0LD0RF_1RC1RG_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_21 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1LE---_0RG0LF_1RE0LE_0RD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_22 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0RB_1LE0RB_1LF1LD_1LG0LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_23 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LE1RD_1LC0RD_1LB0LA_1RF0RC_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_24 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD0LC_0LE0RA_0RE1LF_1RD0LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_25 : ~halts (TM_from_str "1RB1LB_0RC0LE_0LD1RF_1RE0LA_1RC1RG_0RG---_1LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_26 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD0LG_0LE1RB_0RA1LF_1LE0LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_27 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD1RB_0LE1LE_1RE0RA_0RG---_1LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_28 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RG0LE_1LF1LA_0LG---_1LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1507_29 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_1LF1LE_0LA0RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
