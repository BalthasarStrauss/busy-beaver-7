(* RRBA7_524.v — 15 machine-checked BB(7) RRBA proofs (shard 524) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_524_00 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LD0LC_0RB0RE_---1LF_0RG0LA_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0LE1RD_0RE1RF_1LG1RB_1LG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_02 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD1LF_1LE0LE_1LA1LB_---1RB_0LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_03 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD0RF_1RE0LE_0RG1LF_1LG1LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_04 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LA1LD_1LE---_0LC0RE_0RA1RF_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_05 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD0LB_1LE0RD_1LF1LC_0LE0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_06 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LD1LA_0LC1RA_---1LF_1RF0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_07 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_0LE1LF_1LF1RG_0RB1LA_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_08 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB0RE_1LE1LB_1RF0RG_---1RG_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_09 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RC_0LE1LE_0LG0RF_---1LC_1RB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_10 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RG0LE_0LF1LA_1LG---_1LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_11 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RD0LD_0RA0LF_1RA0LG_---1LE_1RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_12 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LE_0LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_13 : ~halts (TM_from_str "1RB0LF_0RC1LD_1RD---_0RE0RA_1LA1RA_1RG1LG_1RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_524_14 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA1LD_1RE1LG_0LD1RF_1LB0RE_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
