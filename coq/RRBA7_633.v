(* RRBA7_633.v — 20 machine-checked BB(7) RRBA proofs (shard 633) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_633_00 : ~halts (TM_from_str "1RB---_1LC0RB_1LG0LD_0LE0RA_1RF0LF_0RF1LA_0LC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_01 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RC_1LE0LG_0RF1LD_0RA1RG_0LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_02 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RA1LD_0LE0LC_1LB1LF_1RG0RA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_03 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1RG_0RE0RE_0RF0LC_1LF1RA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_04 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0LA_1LE1RB_1LF0LC_1LG---_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_05 : ~halts (TM_from_str "1RB---_1LC0LE_1LG0RD_1LE1RD_1RG1LF_0LA1LB_0RC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_06 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LG1LD_1LE0LC_1RF1LF_---0LA_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_07 : ~halts (TM_from_str "1RB1RA_1RC1LA_1LD0LF_0RE0LD_1RA0RG_---1LC_1LA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_08 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RE_0LE---_1RF1LC_1LG0RB_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RE_0LC1LA_1LC0RE_1RG1RA_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_10 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD---_0LE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_11 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LB0LB_1LG1LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_0RE1LC_1RA1RC_1LB1RF_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_13 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_1RG0LE_1LB0LF_1RE---_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_14 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RG_1RE0LA_1LA0LC_0RF1LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_15 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_1LA1LE_1LG0LF_0RF0LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_16 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LG1LA_1RF0LE_0RB1LE_1RB1LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_17 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LG1LD_1RA---_1LA1RF_1LB0RF_0LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_18 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LG1LA_1RA1RE_0LF0RC_0LA1LF_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_633_19 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RF_1RE---_0LC0RB_1LG1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
