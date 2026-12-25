(* RRBA7_290.v — 14 machine-checked BB(7) RRBA proofs (shard 290) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_290_00 : ~halts (TM_from_str "1RB---_0LB0RC_1LD1RC_1LE1LF_1LA1LG_1RB0LD_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_290_01 : ~halts (TM_from_str "1RB0LG_0LC0LF_1RG0RD_0RE0LA_1LF1RE_1LD1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_290_02 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA1RC_---0RE_1RD1LB_1LC1LG_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_290_03 : ~halts (TM_from_str "1RB1LF_0RC0LD_0RD1LG_1RE0LA_0LA0RA_1LE---_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_290_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RC1LD_1LA---_0RB1RB_1RG1LD_0LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_290_05 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RB1LD_1LC0LC_0RC0RA_1RA0LG_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_290_06 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1RC_1LE1LA_0RC0LF_0RF1LG_1LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_290_07 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RG0LE_0LF0RF_0LG---_1LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_290_08 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1LB1LF_1RA1RB_0RG0LE_0RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_290_09 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LF_1LB0RA_---1LC_1LD0RG_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_290_10 : ~halts (TM_from_str "1RB---_0RC0RD_1RD1RB_1RE1LB_1LF0RA_0LG0LE_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_290_11 : ~halts (TM_from_str "1RB---_1LC1RA_0RB1LD_1RD0LE_0RG0LF_1RE0LC_1LE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_290_12 : ~halts (TM_from_str "1RB---_1LC1RD_1RE0LD_1RE0LF_1RB0RA_0RB0LG_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_290_13 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1RD_1LF1RE_---0RC_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
