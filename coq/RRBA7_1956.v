(* RRBA7_1956.v — 30 machine-checked BB(7) RRBA proofs (shard 1956) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1956_00 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE0RG_1LB0RB_1LE1RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_01 : ~halts (TM_from_str "1RB0LD_0LC1RA_0LG1LA_0RA1LE_0LF1LC_0RB---_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_02 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RG_1LE0RA_1RA1LF_1LA---_1LE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_03 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LA0RD_1LG1RC_0LF---_0RF1RD_0LF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_04 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LE_1LE1RD_0LA1LF_0RD1LC_0RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_05 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LA_1LE---_0LF1LC_1RE1LA_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_06 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_0LF0LE_---0RC_1RB1LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_07 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RB_1LG0LE_---1LF_0LC0LD_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_08 : ~halts (TM_from_str "1RB0RB_0RC0RA_1LD0LF_1LE1LC_1LA0LD_1RB1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_09 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LB1RD_0LB1RC_1LB0LF_0LA0LG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_10 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RF1LD_0RA1LE_0LF1LC_0LG1LF_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_11 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LF_1LE1RD_0RC1LC_0LA1LG_1LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_12 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RC_0LA1LE_0LF0LB_0RB---_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_13 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LD---_1LE0LE_0RA0LF_0LD1LG_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_14 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LA0LD_1LE---_1LB1RE_0RA1LG_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_15 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE0LD_0LC0LF_1RA1RC_1LC0RE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_16 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA0LD_0RA1LE_1LG0LC_1LA0RA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE1LD_1RC0RE_1LF0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_18 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LB0RD_0LE1RD_1LF0LF_0LG0LA_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_19 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RA_0LB0LG_0LF0LD_0LA0LB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_20 : ~halts (TM_from_str "1RB1LB_0RC1RB_0LD1RD_1RE0LF_1RC1LA_---1LG_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_21 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD1RC_1LE1LF_1LB---_0RB1LG_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_22 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RC_1LG1LE_0RF0LA_1LB0RB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_23 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_0LE0RB_1LC0RG_0LD1RD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_24 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA1RC_0LE0RB_1RG0LF_0LG---_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_25 : ~halts (TM_from_str "1RB1RA_1LC0LG_---0LD_0RE1LB_1LD1RF_1RE1LA_0LD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_26 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RE0LD_1LB1LF_---0RA_1LG0LC_0RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_27 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LD---_0RF1LE_1RA0LB_1LF0LG_1LF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_28 : ~halts (TM_from_str "1RB1RD_1RC1LG_1RD---_1RE1LF_1LD1RF_0LG0LD_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1956_29 : ~halts (TM_from_str "1RB1RE_0LC---_1LE0RD_1RC1RG_0RG0LF_0LC1LG_0LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
