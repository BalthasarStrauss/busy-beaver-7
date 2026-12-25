(* RRBA7_279.v — 22 machine-checked BB(7) RRBA proofs (shard 279) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_279_00 : ~halts (TM_from_str "1RB0LB_0RC0LF_0RD0RB_1LD0LE_1LA1LG_1LF1RB_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_01 : ~halts (TM_from_str "1RB0RC_1LA0RD_---1RD_1RE0RB_1LF1RE_0LA1LG_1LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD---_1LE0LB_0RG1RF_0LD0LF_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_03 : ~halts (TM_from_str "1RB1LB_0LC0RC_1RD0LD_1RE0RF_1RA0RE_0LG---_1LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LA_1LF1LE_1LA0RG_0LB1RE_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_05 : ~halts (TM_from_str "1RB1LE_0LC1RG_---1RD_1LA1LF_0RD0LD_0RG0LA_0RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_06 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RC1LD_0LE0LG_0RA0LF_---1LG_0LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_07 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD1RE_1LE1LC_0LF1LA_0RA1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_08 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RB_1LB1RG_0LF1LC_1LB0LB_1RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_09 : ~halts (TM_from_str "1RB0RA_0LB0LC_1LD1LE_1RA1RD_0RG0LF_---1LG_0RD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_10 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RA_0LE1RC_1LF0LD_0LG0LB_1RB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LG_0RD1RE_1LF1RB_1LG1RC_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_12 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD1RG_0LA1RE_0RF1LB_1RG---_0RD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LA_1RE1LE_1LC0RF_1LE0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_0RE---_1RF0RB_1RB0LA_0RG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_15 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA0LD_0RE1LF_0RD1LF_1LB0LC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_16 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RD_1RC0LE_1LB1LA_1LG0LD_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_17 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LD1LD_0LE---_1LF0RG_1LA0LC_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_18 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA0RD_0LF1LA_0RB1RF_0LC0RG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_19 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD1RF_1LB0RA_1LC1LG_---1LG_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_20 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LB0LE_0LA1LF_0LG0RB_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_279_21 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LF_1LB0RA_---1LC_1LD1LC_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
