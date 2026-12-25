(* RRBA7_327.v — 19 machine-checked BB(7) RRBA proofs (shard 327) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_327_00 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0LF_0RE1LE_1RF0RA_1LD0LG_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_01 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0LG_0LE0LD_1RA1LF_0LD0RG_0RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_02 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_0LE0RD_1LF0RG_0RB1LA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_03 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF0LE_0RA0RD_0LB1LG_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_04 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_0LB1RC_0LA1LF_1LG1LB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_05 : ~halts (TM_from_str "1RB---_1LC1RE_1LF1LD_1LA1LG_1LC0RE_0LC1RB_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RC_0RG0LE_1RG1LF_1LG0LB_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_07 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0RA_1LF0LE_1LG0RD_0LA0LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_08 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LA0LD_1LE0RE_1RE0RC_1LG0RB_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_09 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LA_---1LC_0LF1LF_1RC1RG_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_10 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LB_1LE0RG_0RF0LF_0RC0LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_11 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LE1LD_---0LE_1LB1LG_1RA0RF_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_1RG1RE_0RD1LF_0RD0LG_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_13 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_0RE1LC_1RA1RC_1LB1RF_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_14 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LE0LD_0RC1LG_0RF0RB_1RE---_1RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_15 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RF1LD_1LA1LE_0LG0LC_0RB0RA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_16 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LE_1LB0RA_1LF1LC_1RG0RG_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_17 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RD1RC_1LE0LE_0RF1LA_0RG1RB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_327_18 : ~halts (TM_from_str "1RB1LE_0RC1RE_1RD0RA_0LE0LF_1RA1LD_0RB0LG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
