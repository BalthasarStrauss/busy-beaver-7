(* RRBA7_278.v — 13 machine-checked BB(7) RRBA proofs (shard 278) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_278_00 : ~halts (TM_from_str "1RB0RA_0RC1RA_1LD1LA_0LE---_1LF0LE_1LG1LC_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_278_01 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RE0LD_1LB---_1LG0RF_1RB0RC_1LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_278_02 : ~halts (TM_from_str "1RB1RG_0LC---_1RG1LD_1RE0LE_1LC0LF_0RF0RG_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_278_03 : ~halts (TM_from_str "1RB---_0LC1LC_1RD1LB_1LB1RE_0RG1RF_0RE0RD_1LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_278_04 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD1RC_0RF1LE_0LD1LB_0RG0RA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_278_05 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0LF_1LA1LE_1LG0RF_0RA1LD_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_278_06 : ~halts (TM_from_str "1RB0LB_1LC0RA_0LD0LD_1LE0LG_1RF1LB_0RF1RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_278_07 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD---_0LG0LE_0RA1LA_1RB1RG_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_278_08 : ~halts (TM_from_str "1RB0RC_0LA1RG_0LD0LG_1LE0RA_0LF1LF_1RD1LD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_278_09 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RF_1RC1LC_---0LB_1RD0RG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_278_10 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0RF_0LA1LE_1RA1LB_0RG1LC_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_278_11 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_---1RB_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_278_12 : ~halts (TM_from_str "1RB1RD_0LC1RG_1LD1LD_1RA0LE_0RF0RB_1RF0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
