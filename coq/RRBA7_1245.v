(* RRBA7_1245.v — 30 machine-checked BB(7) RRBA proofs (shard 1245) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1245_00 : ~halts (TM_from_str "1RB---_0LC1LF_1RF0RD_0LE1RG_1LB1LC_1LE0RD_1RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_01 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RD1LB_---1RE_0LF0RC_0LB0RG_0RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_02 : ~halts (TM_from_str "1RB0LC_1LC1LF_0RE1LD_1LB1LA_0RE0RF_---1RG_0RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_03 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1LD1RF_1RE0RB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_04 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LD_1LC0RB_1LF1LG_---1RG_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_05 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RA_1LE0LF_0RG0LA_---1LE_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_06 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RD_1LE1RA_0RC1LA_0LG0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_07 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1LA_1LE1RG_1LA1RA_---1LC_0RD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_08 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RG_0LE0LF_1RB1LD_---1LE_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_09 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_0RE1LB_1LG1LF_0LA0LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_10 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1LE1LE_1LF0LC_1LB---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_11 : ~halts (TM_from_str "1RB1LB_0RC0RF_0LD0LE_1LA0LG_1LD0RC_1RB0RB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_12 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LG0LD_1LA---_1RF0RE_1LA0RC_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_13 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RG_1RA1LB_0LB1LF_0LA1RC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_14 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD---_1RF0LE_0RA1LD_1RG1RD_1LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_15 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LD1LB_0RA0LG_0LF1RB_1LF0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_16 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD0LE_1RA0LE_0RA1LF_1LG0LD_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_17 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LF1LD_1RA0RA_1LB1RC_1RA1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_18 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA1LD_0LC1LG_0RF1LE_1RA0LE_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_19 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD1LE_1LA1LG_0RF0RD_---1RE_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_20 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LA0LD_0RE1LA_1RF---_0RG0LD_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_21 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LD0LC_1RE0RA_1RF1RB_1RA---_0LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_22 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RD0LE_0RA1LF_1LE0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_23 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD1LB_1RE---_0LA1LF_0RB1LA_1LE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_24 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RG_0LE0RB_1LE0LF_0RC1LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_25 : ~halts (TM_from_str "1RB0RC_0RC1LB_1RD0LB_1RE1RC_1LF1LE_1RA0LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_26 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD1LB_1RA0LF_0LC1RB_1RA1LG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_27 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LD_1LE1LB_1LA1RG_---0RG_1RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_28 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LE1LD_1LC---_1LF0RA_1LG0RA_1RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1245_29 : ~halts (TM_from_str "1RB1RG_1LC---_0RA1LD_1RE0LG_1RA1RF_1LD1RD_0RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
