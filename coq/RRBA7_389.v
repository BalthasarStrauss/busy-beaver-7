(* RRBA7_389.v — 16 machine-checked BB(7) RRBA proofs (shard 389) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_389_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA0LF_1RA1LF_1LC---_0RE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_01 : ~halts (TM_from_str "1RB0RB_0RC1LD_0LD1RE_1LB1LF_1LD1RC_0LA0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_02 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LF1LD_1RE0LG_---0RC_1RA1LC_0RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_03 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RC0LD_0RE1LB_1RA1RG_0RG---_1RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_04 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RA1LD_1RD1LE_0LF0LC_1RC0LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_05 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LG1LD_0LE1LA_1RF0RF_0RE1LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_06 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD1RF_0RD1LE_1RA0LB_1RA1RC_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_07 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0LF_0LA0RD_1LG1LF_---0LA_1LB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_08 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD1LB_0LE0RF_---1LC_1RA1RB_0RF0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_09 : ~halts (TM_from_str "1RB1LD_1RC0RA_1RD0LF_0LA1LE_1LG0LC_0LG1RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_10 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RD1RC_1LE0LC_1LC1LF_0LG1LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1RF_1RA0LE_1LA0LC_1LF1LG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_12 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0RA_1LE0RG_1LB1LF_1RA0LE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_13 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_1LF0LC_0RF---_1LG0RB_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_14 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF1RD_1LA1RG_0LB1LA_1LF0LD_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_389_15 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RE0LD_1LE---_1LF1LA_1RF1LE_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
