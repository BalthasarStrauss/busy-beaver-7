(* RRBA7_813.v — 18 machine-checked BB(7) RRBA proofs (shard 813) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_813_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RA_1LA---_1RE1LF_0RG0LA_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_01 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD1LE_1RA0LE_1RF1LD_1LB1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_02 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LG1LD_1RA0LC_1RG0RF_0RD---_1RD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_03 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_1LE1LF_1RD1LA_1LD0RG_0LB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_04 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD1LE_1LA1RA_0RF1LA_---1RG_0RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD1LC_1LE0RF_1RB1LG_0RB0RA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_06 : ~halts (TM_from_str "1RB0LG_0LC1RA_1LG1LD_0LE0LF_1RF0RF_0RB1LF_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_07 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA0LG_---1RE_0RF1RG_0RB0LB_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_08 : ~halts (TM_from_str "1RB0LB_1LC1LF_0RC1LD_1RE0LG_0LG1RF_1LB0RE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_09 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB0RE_1LF1LB_1RA1RG_1RF0RE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LD1RE_0RG1LF_0RD1LA_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_11 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1RF---_1LA0RB_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_12 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LC0LD_1LE1LG_0LF1LA_0RA---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_13 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LD1RC_---0LE_1LF1LG_1RB1LA_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_14 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD1RA_1LB1LE_0RA0RB_0RG---_1RD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_15 : ~halts (TM_from_str "1RB1LF_0LC1RG_1LC0LD_1LE1LG_1RA1LA_---0LE_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_16 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA1LD_1RE0LC_1RF1RE_1RA1RD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_813_17 : ~halts (TM_from_str "1RB---_0LC1RE_1LG1LD_1RB0RF_1LF0RB_1LC1LE_1LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
