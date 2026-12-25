(* RRBA7_246.v — 16 machine-checked BB(7) RRBA proofs (shard 246) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_246_00 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD1RB_---0RB_1LF0LA_0RG0LE_1RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_01 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_0RF0LC_0LD0RB_0RG1RE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_02 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RB_1LF0LA_1LC0LG_0RC---_1RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_03 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1LG_1LA1RA_0RB0LA_0LE1LC_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_04 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RE0LD_0LB0LF_0LA0RF_0RG0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_05 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD1RF_---1LE_0RG1LF_1RA0LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_0RE---_1LB0LC_1RB0RF_0LE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0RD1RE_1LF1RB_0RE1LB_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LF_1LC1RB_0LG1LC_1RD0RF_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_09 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RE1LE_1RA0LG_1RC0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_10 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA1LE_0LG1RE_0RF0LD_1RA0RB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_11 : ~halts (TM_from_str "1RB1LE_1LC1LD_---0RD_0LA1RE_1LB0RF_0RG1RF_0LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_12 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RA_0LE1LB_0RF1LF_0LB---_0LE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_13 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD1RF_---1LE_0LA1LB_0RG1RA_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_14 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RC_1LE1LG_1LF---_0RF0RC_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_246_15 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_---1RE_0LF0LG_1RA1LG_0LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
