(* RRBA7_308.v — 19 machine-checked BB(7) RRBA proofs (shard 308) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_308_00 : ~halts (TM_from_str "1RB0RG_0RC1RB_0RD0RC_0RE1RA_1LE0LF_1LC0LF_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD0LC_0LE0RB_1LF---_0LB1LG_1RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD0RC_1LE---_1RB0LG_0RB1LE_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_03 : ~halts (TM_from_str "1RB0RF_0RC1RG_0LD1LD_1RE1LE_1LC0RA_0LE0LA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_04 : ~halts (TM_from_str "1RB1RA_0RC0RB_0RD1RA_1LE---_1LE1LF_1RF0LG_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_05 : ~halts (TM_from_str "1RB1RD_1LB1RC_1RA0LD_1RF1LE_0RF0LC_1LE1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_06 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA0LE_0RE1RD_1LC0RD_0LE0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_07 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LC0LD_1LE1LA_1RE1RA_---1LG_0LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_08 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RD_1LE0RA_0RA1LF_---1LG_1LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_09 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_1RB1LB_1LG1LF_0LA1LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_10 : ~halts (TM_from_str "1RB---_1LC1RC_1LF0RD_0LG1LE_0RB1LA_1LE1LC_1LG0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_11 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_1LB0RE_0LE0LF_1LG1RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_12 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LF1LA_1LE0RB_1LG1LD_---0LE_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_13 : ~halts (TM_from_str "1RB1RD_1LC0LB_1LF1LD_1LE0RF_1LB1LA_1RA0RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_14 : ~halts (TM_from_str "1RB1RE_0RC1LD_1RD0RF_1LA1LB_0RA0LB_---1RG_0RE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_15 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA0LE_0RB1LF_0LG0LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_16 : ~halts (TM_from_str "1RB1RD_0LC1LC_0RF1LD_1RE0LB_0RF1RA_1LE1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_17 : ~halts (TM_from_str "1RB0LD_0RC1LB_0RD0RA_1LE1RG_0LF0RB_1LC1LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_308_18 : ~halts (TM_from_str "1RB0LE_0LC0RF_---0LD_1RE0RA_1LA1LF_1LG1RC_1LE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
