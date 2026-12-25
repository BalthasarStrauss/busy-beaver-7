(* RRBA7_500.v — 17 machine-checked BB(7) RRBA proofs (shard 500) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_500_00 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RC_0LE1LA_1RG0RB_---1LB_0RG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_01 : ~halts (TM_from_str "1RB0RE_1RC1RD_1RD0LF_1LE1RA_0RD1LC_0LG0LE_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_02 : ~halts (TM_from_str "1RB1LD_1LC0RA_0LG1LA_1LE0LC_0LB0RF_1LC1RF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_03 : ~halts (TM_from_str "1RB0LG_0RC0LD_0RD1LE_1LC1RD_0LC0LF_0LA0RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_04 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RE_0RF0LC_0RB0RA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_05 : ~halts (TM_from_str "1RB---_1LC0RG_0RD0LC_1LE0LA_1LF0RB_1RB0LD_1RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_06 : ~halts (TM_from_str "1RB0LC_0LA1RE_1RD1LD_1LE0LF_1LA0RE_0LG0LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_07 : ~halts (TM_from_str "1RB0RF_1LC---_1RE0LD_0RE1LC_1RA0LF_1LB1RG_1RC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_08 : ~halts (TM_from_str "1RB0RB_0RC0LG_0LD1RG_0LE1LB_---1LF_0LA1LD_1RC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_09 : ~halts (TM_from_str "1RB1RG_0RC1LB_1LD1LE_0LE---_0RA1LF_1RA0LC_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_10 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LB1RC_0LE0LG_---0LF_0RF1LC_0LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_11 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD1LC_1LD1LE_0RB1LA_1RB0LC_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_12 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_0LB1RC_0LA1LF_1LG1LB_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_13 : ~halts (TM_from_str "1RB0RG_1LC1LE_0LE1LD_0LB---_0LF0RA_1LG1LD_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_14 : ~halts (TM_from_str "1RB1LB_0LC0RF_0LE0RD_1LE1LF_1LA1LG_1RB1RC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_15 : ~halts (TM_from_str "1RB1LE_0RC1LC_0LD0RD_1LA1RD_0LF1LG_0RD---_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_500_16 : ~halts (TM_from_str "1RB1RE_1RC1RC_1LD1RF_0RC1LE_1RA0LD_0RG0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
