(* RRBA7_265.v — 16 machine-checked BB(7) RRBA proofs (shard 265) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_265_00 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RF1LD_0LE0LC_0RA0RG_0LB1RE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_01 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LF_1RE0RD_---0RB_1RG1LC_1LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_02 : ~halts (TM_from_str "1RB1RG_1LC1RE_0RB1LD_1RB0LF_1RA0LC_1RC1LC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_03 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RD_1RC0LE_1LB1LA_1LG0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_04 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD1LG_0LA1LA_1RG1RF_0LG0RD_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_05 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1LG0LC_1LF0RB_0RB---_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_06 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LG0RA_1LE---_1LF0RB_1RC0LC_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_07 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LD1LB_0RA0LF_0LC1RB_1RA1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_08 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD1RA_0RA1LE_1LA0LF_1LG0LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_09 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1RB_0RE1LE_1LF0LA_1LG0LG_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_10 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LF0LD_1LE1LG_1RF0LB_0RF0RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_11 : ~halts (TM_from_str "1RB1RG_1LC1RA_---0LD_1LE1LF_0RB0RG_1LG0LC_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_12 : ~halts (TM_from_str "1RB---_1LC0RF_1LF1LD_1RE0RE_1LC1RB_1LG0RB_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_13 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RA_1RE0LF_1LF1RB_1RB0LG_0RG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_14 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LD0RE_1LF1LC_0LD1RC_1LG0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_265_15 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA1LF_1RA1LG_0LC---_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
