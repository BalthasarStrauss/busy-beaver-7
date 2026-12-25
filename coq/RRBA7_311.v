(* RRBA7_311.v — 13 machine-checked BB(7) RRBA proofs (shard 311) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_311_00 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RC_0RB1LE_0LF0LA_1LG1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_311_01 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD0RG_1RE0RA_1LC1LF_1LE1LB_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_311_02 : ~halts (TM_from_str "1RB0RC_1RC1LC_1LD1RA_1LE0RB_1RC0LF_0LG1LA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_311_03 : ~halts (TM_from_str "1RB0RD_1RC0LF_0RD---_1LE1RD_0LB1LG_0RC1LC_0RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_311_04 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RF_0RE1LA_1RC---_0LE1RG_1RD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_311_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RF_1LG1LE_1LF0LB_0RC1RB_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_311_06 : ~halts (TM_from_str "1RB0RE_0RC0LF_1RD1RF_1LD1RA_1LA---_1RC0LG_0RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_311_07 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RE0LD_0LB1LD_0LC0RF_0LF0RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_311_08 : ~halts (TM_from_str "1RB1RF_0LC1RA_0LD1LD_1RD0RE_1RA1LB_1RG---_1LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_311_09 : ~halts (TM_from_str "1RB---_0LC0RE_0RA1LD_1RE0LC_1RF1RD_1LC1RG_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_311_10 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD0LE_1LA0RD_1RF1LF_1LD0LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_311_11 : ~halts (TM_from_str "1RB1RE_1RC1RC_1LD1RF_0RC1LE_1RG0LD_---0RA_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_311_12 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0LD_0RC---_1LF0RB_1LG1LE_1RF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
