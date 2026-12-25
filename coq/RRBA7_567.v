(* RRBA7_567.v — 23 machine-checked BB(7) RRBA proofs (shard 567) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_567_00 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LD0LC_0RA0RF_1RA0LG_---1RE_1LF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_01 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RF_1RE0LF_0RE1RC_0LE1LB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RA_1LA---_0RG0RF_1LB0RB_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_03 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LG1LD_1LA1LF_0RA1RE_1RB0LC_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_04 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0RD_0LA0RE_1LF1RE_0LC1LG_1RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_05 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RF1LD_0RE---_0RA0LF_0LG0RD_1RE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_06 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RC_0RF1LF_0LG1LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_07 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LD1RG_1LE0RF_1LA0LD_0LB1RB_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_08 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0LG1LE_0LF1LC_1RC---_0RE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_09 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD0LE_1LD0LA_1RC---_0RA0LG_0LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_10 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_0RE1LB_1LG1LF_0LA0LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0LE1LG_0LF---_1LA0RF_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_12 : ~halts (TM_from_str "1RB1RE_1RC1LC_0LD0RF_1LE1RD_0LB1LB_---0RG_0RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_1LE1LB_1RF1LA_0LE0RB_0LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_14 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_1LE0LF_1LA---_0LG0RD_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_15 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1RG_1LA0LF_0LD0RG_1LB0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_16 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RA_1LE0LA_0LA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_17 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD0RG_1LF1LE_1RC1LC_0LA0LB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_18 : ~halts (TM_from_str "1RB1RC_0RC1LG_0RD1LE_1LC1RD_0LF0LB_0LA---_0LB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_19 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RB1LA_1RB0RB_1LC1LF_1LE0RG_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_20 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1RE0RB_0LE0LA_0RC1LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_21 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RE1RA_1RC0LB_1LD1RG_0RE1LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_567_22 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD1RA_1LE0LG_0RG0LA_---1LE_1RD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
