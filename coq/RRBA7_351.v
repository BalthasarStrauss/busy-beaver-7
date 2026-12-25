(* RRBA7_351.v — 11 machine-checked BB(7) RRBA proofs (shard 351) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_351_00 : ~halts (TM_from_str "1RB0RA_1LC0LB_0RF0LD_1LE---_1RF1LA_1LB1RG_0LG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_351_01 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_---0RE_1LF1RE_0LA1LG_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_351_02 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD1LD_0RB1LG_0LF1RD_---0LD_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_351_03 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1RA_0RE---_1LB0RB_0RG0RE_1LG0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_351_04 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG0LE_0RA0RF_1LC---_0RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_351_05 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LA1LD_1RA0LF_1LD1RD_1LB0LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_351_06 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD0LA_1LC1LE_1RG1LA_---1LB_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_351_07 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LF1LD_1RE---_1LB0RE_0LB1LG_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_351_08 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD0LB_0LE0RF_1RE0RB_0RA0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_351_09 : ~halts (TM_from_str "1RB1RE_1RC1RG_0LD---_0RB1LA_1RA0LF_1LG1LD_0RE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_351_10 : ~halts (TM_from_str "1RB---_1RC1RD_1RD1RB_1LE1RA_1RG0LF_1LG0RG_0LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
