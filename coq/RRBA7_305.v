(* RRBA7_305.v — 20 machine-checked BB(7) RRBA proofs (shard 305) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_305_00 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB1RE_0LF1LC_1LD0RC_---0LG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_01 : ~halts (TM_from_str "1RB1RE_0LC1LG_0LD1LD_0LE1LB_0LF0RA_1RF1RA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_02 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RA_1LD0LE_0LF1RC_1LB0LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_03 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LF0LD_1RE0RA_1RE1LC_0LC1LA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LD0LC_1LE0LF_0RB1RG_0LC0LE_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_05 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0RA_1LE1RF_0LA1LD_1RD0RG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_06 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LG0LD_0RD1LE_1RF0LC_1LA0RF_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_07 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RF0LD_0RE1LD_1LC0RB_1RE0LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_08 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LF1LD_1RE0LC_1LA0RE_0LA0RD_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_09 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD1RF_1LD1LE_0RB1LB_---1RA_0RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0LD_1LA1LE_0LD0LF_0RC0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_11 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD0LB_1LB1LE_0LG1LF_1RA0LD_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LC_1LE0LG_1LF0RB_1RB0LD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_13 : ~halts (TM_from_str "1RB---_1LC0LE_0LD1LD_1RD0RE_1RG1LF_0LC1RG_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_14 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LD1RC_---0LE_1LF1LG_0RF1LA_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_15 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LA1LC_0RG1RE_0RB0LF_0RD1LF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_16 : ~halts (TM_from_str "1RB1RG_1LC1RG_0LD0LC_0LE0RF_1RF1LC_0RA---_0LD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_17 : ~halts (TM_from_str "1RB0RB_0RC0RA_1LD0LF_1LE1LC_1LA1RF_1RB1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1RE1LE_1LF0LC_1LG1RC_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_305_19 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD---_1RA0LE_0RA1LD_1LG1RG_1LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
