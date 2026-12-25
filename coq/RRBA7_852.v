(* RRBA7_852.v — 23 machine-checked BB(7) RRBA proofs (shard 852) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_852_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0RD_0RB0LE_0LF0LG_1LG1LB_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_1LE---_0LC0RB_1RB1RG_1LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA1LD_1RC1RA_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LD_0RD1RB_0LC1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_04 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RA_0LB1RG_0LF0LD_0LA0LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_05 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA1LD_0LB0RE_---1RF_0LG0RD_1LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_06 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1RF1LA_---0RB_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_07 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD1RA_1LE---_0RG0LA_0LB1LE_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_08 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LD1LC_1RE1LE_0LA0RA_1RC0RB_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_09 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1LG_0LA0RD_1LF1LC_1LA0LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_10 : ~halts (TM_from_str "1RB1RB_0LC1RF_1RE1LD_0LE---_1RF1LF_1LG0RA_1LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_11 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD1LF_1LE0RA_1LB0RA_1LC1LG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_12 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0LE_1LC0RA_1LF1LC_1RA0RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_13 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RB_1LE1RG_0RF1LB_1RF0RC_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_14 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RA_1LA---_0LF1RG_0RF1RC_1LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_15 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RF_1LE1RG_0RG1LF_1RC0LE_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_16 : ~halts (TM_from_str "1RB1RC_1RC1LD_1RD0LE_1LC1RA_---1LF_0RG0RB_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_17 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RE1LD_1LE0LC_1RA0LF_0RG---_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_18 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RF1RE_1LF1RB_---0RG_1RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_19 : ~halts (TM_from_str "1RB1RC_0LA0LE_1LD0RA_1RC0LE_1LF1LG_1LC0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_20 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LA1LD_1LB1LG_0RA1RF_---0RA_0LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_21 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RF_1RE0RB_1LC---_1LG1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_852_22 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0LG_0RF1LE_1RG0LD_1RF0RG_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
