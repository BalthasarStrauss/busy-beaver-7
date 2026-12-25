(* RRBA7_598.v — 18 machine-checked BB(7) RRBA proofs (shard 598) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_598_00 : ~halts (TM_from_str "1RB1LC_1LA0RA_1LD0LF_0LB0RE_1LF1RE_1LG1LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA1RB_0RB1RA_0RA1LF_1RD0LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_02 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1LB1RE_1RD1RA_0RF1LG_1RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_03 : ~halts (TM_from_str "1RB0LG_1RC0LE_0RD1RA_1LE0LB_1RF0LF_0LA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_04 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA0LD_1LE0LG_1LA---_1LE0RC_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_05 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD0RB_1LE1LG_0LF1LC_1RG---_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_0RD1LA_1LB1RF_1RA1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_07 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_1RB1LB_0LG1LF_0LA1LD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_08 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RB1LD_1RA0LC_1LC0RF_1RG---_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_09 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA---_1LF0RE_0LD1LA_0LG0LF_1RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_10 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1LE0RB_0LD1LF_0LG---_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_11 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_0RD0LA_1RC0LF_0RG0LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_12 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1LB_1LA0LE_0RF0LC_0RG0RC_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_13 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RF_1LE0LD_1LA1LG_1LD0RB_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_14 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LB1LD_1RE0RA_---0RA_0LG0RE_1LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_15 : ~halts (TM_from_str "1RB1RC_0LA0LE_1LD0RA_1RF0LE_1LF1LG_1LC0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_16 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA---_1LF1LE_1RF0LD_1RF0RG_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_598_17 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LC1LE_0RA1LF_1RG0LE_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
