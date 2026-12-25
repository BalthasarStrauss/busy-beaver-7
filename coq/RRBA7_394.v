(* RRBA7_394.v — 23 machine-checked BB(7) RRBA proofs (shard 394) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_394_00 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LD0RC_1LE0RA_1RA1LG_1RD---_0LD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_01 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LF1LD_1LE1RE_1LF1LG_1RF0RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LG0LD_1RA1LE_1LF0RA_0RB0LC_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_03 : ~halts (TM_from_str "1RB0RC_1LA0RD_---1RD_1RE0RB_1LF0LC_0LA1LG_1LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RE0LD_0RA1LC_0RF1RC_0LB1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_05 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LB1RA_0RF1LE_0LA0RD_1RG---_0RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RA0LD_1LE0LF_1RB1LF_0LC1RG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_07 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD1LE_0RB0LF_0RF0LA_0RD0LG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_08 : ~halts (TM_from_str "1RB0LF_0LC1RD_0RB1LA_1RE0LC_1RB1RG_1RC1LC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_09 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RD1RC_1LE0RC_1LF---_0LB1LG_0LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_10 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE0RD_1RC0RG_0RA0RB_0LB---_0LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_11 : ~halts (TM_from_str "1RB---_1LB1RC_0RD0RB_1LE0LD_1LF1LC_1RA0LG_0LF1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_12 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LA0LE_0LA1LF_0LG1LB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_13 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LE0LF_---0LA_1RD1LG_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_14 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RF1LA_---1RE_0LF1RB_1RA1LG_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_15 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0LE_---1LE_1LG1LF_0RB0LC_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_16 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RE1LE_1RA0LG_1RA0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_17 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RD_1RC0LE_1LB1LA_0LG0LD_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_18 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RF1LD_1LA1LE_0LG0LC_0RA---_0RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_19 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RG1LD_1RE1LA_---0RA_0LB0RE_0LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_20 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD0RC_1LA1RA_0LA1LF_0LG1LA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_21 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RE1LC_1RF1RF_1LD0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_394_22 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RB1LA_1LE0RB_1LC1LD_0LG---_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
