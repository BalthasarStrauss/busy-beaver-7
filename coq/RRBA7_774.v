(* RRBA7_774.v — 30 machine-checked BB(7) RRBA proofs (shard 774) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_774_00 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RD1RC_1LE0RC_1LF---_0LB1LG_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_01 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LC1RA_1RE0LA_---1LB_0RG0LD_0RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_02 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_0LE0LD_0RF0RC_1RF1RG_1LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_03 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LF_0RE1LE_1RF0RA_1LD0LG_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_04 : ~halts (TM_from_str "1RB0RD_1LC1LF_1LE0RD_1RC1RD_---1LB_0LA0LG_1RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_05 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0LA_---1RE_0RF1LC_1LB1RF_1LE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_0RA1RB_1LG---_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_07 : ~halts (TM_from_str "1RB1RA_0RC0RB_0RD1RA_1LD1LE_0RF0LE_0LG0LF_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_08 : ~halts (TM_from_str "1RB0RC_1LA0RD_---1RD_1RE0RD_1LF0LC_0LA1LG_1LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_09 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RA_0LF0LE_0RB0LD_0RE0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_10 : ~halts (TM_from_str "1RB1RD_1LC1LE_---1RA_0LB1RF_1LG0RD_1LB0LC_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_11 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LE1LD_1RB0LG_0LC1LF_1RA0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_12 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_1RB0LE_1LB1LF_1LA0RC_0LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_13 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0RF_1LE0RB_0LF0LC_1LG0LE_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_14 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RD0LD_0LE0RG_1RF1LE_0RA0LD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_15 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1LE0RB_---1LF_1LB0RG_0RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_16 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0RF_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_17 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD1RE_1LA0LD_1RA1LF_1LG0LF_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_18 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RC_1LF0RE_0LA1LA_0LD1LE_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_19 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LE0LC_1RA1LF_0RG1RB_0LE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_20 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RD0LE_0RA1LF_0RC0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_21 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RF_0RE1LA_1RE0RB_1LD0RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_22 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RB_1LE0RC_1LC1LF_1LG0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_23 : ~halts (TM_from_str "1RB0LG_0LC0LB_1LF0LD_0RE---_1LD0RF_1RG0RA_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_24 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RA0LD_1LE1LA_0RD0LF_0LC1LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_25 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LB1RD_1LE1RC_0LC0LF_0LA1LB_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_26 : ~halts (TM_from_str "1RB0RB_1LC1RE_---0LD_1RE1LF_1RB0RG_1LG0LC_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_27 : ~halts (TM_from_str "1RB0RC_0LC0LE_1RC0RD_1LB1RD_---0LF_1RG1LF_0LG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_28 : ~halts (TM_from_str "1RB0RD_0RC1LD_1LB1RC_1RE0LE_0LA1LF_0LG1LB_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_774_29 : ~halts (TM_from_str "1RB1LB_0LC1LE_---0LD_1RE0RE_0RF1LF_1RG0LA_1LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
