(* RRBA7_1771.v — 30 machine-checked BB(7) RRBA proofs (shard 1771) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1771_00 : ~halts (TM_from_str "1RB0LF_0LC1LA_---1RD_1RE0LA_1LB0RG_0RD1LE_1RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_01 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RG_1LE1RG_1LA1RA_---1LC_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_02 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RF_0RC0LE_0RD0LD_1RB---_1LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_03 : ~halts (TM_from_str "1RB0RB_0RC---_1RD0LF_1LE1RD_0RC1LC_0LA1LG_1LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_04 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RB1LD_0RA1LE_0LF1LC_0LG1LF_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_05 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_1LB1RC_1LG0RA_0LE---_1RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_06 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_---1RE_0LF1RB_1RA1LG_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_07 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD---_0RG0LE_1RA0LF_0LE1LD_1RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_08 : ~halts (TM_from_str "1RB1RD_1LC0LF_---0LD_1RE1LB_1RA0LC_0RG1RF_1RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_09 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RF_1LB0RA_1LC1LG_0RA1LF_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_10 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RB0LD_0RE1LF_1RC---_0LG0RD_1LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_11 : ~halts (TM_from_str "1RB1RF_1RC1LF_1RD0RF_1LE1RB_1RD0LB_0RA0RG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_12 : ~halts (TM_from_str "1RB1RF_1RC1LG_1RD1RD_1RE0LE_1LF1RA_0RA0LB_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_13 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LG0RD_0RC0RE_0RF0RB_0RD---_1LA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_14 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA1RA_1LF0RE_0RB1RE_1LG0LC_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_15 : ~halts (TM_from_str "1RB1LF_0RC0LF_0RD---_1RE1RD_1LA0RD_1LD1LG_0LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_16 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD0LE_1RA0LE_0RA1LF_1LG0LD_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_17 : ~halts (TM_from_str "1RB---_0LC1RG_1LC0LD_1LE1LG_1RF1LA_0RG1LF_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_18 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1LD_0RE0RA_0RC1RE_1RA1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_19 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RE1LA_1RF0LA_0RB0RB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_20 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RD_0RE1LA_1RF1LC_1RG0RB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_21 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RG_0RB1LE_1RF1LA_1LA1RA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_22 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RG_0LA---_0RF1LA_1RG0LF_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_23 : ~halts (TM_from_str "1RB1LC_0LC1RG_1LF0LD_1LE1LG_0RF1LA_---1RA_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_24 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RD---_0RF1RE_1LB0RD_1LG0LD_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_25 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1RF_0RF1LE_1RA0LD_1RG---_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_26 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD1RD_0RF0LE_0LD1LD_1RA0LG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_27 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1RF_1LB1LE_0RC1LA_0RG---_1RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_28 : ~halts (TM_from_str "1RB1RE_0LC---_1RG0LD_0RE1LC_1LF0RG_0RA1LC_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1771_29 : ~halts (TM_from_str "1RB0LG_0LB1RC_1RD---_0RE1RE_1LE0LF_1RA0LA_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
