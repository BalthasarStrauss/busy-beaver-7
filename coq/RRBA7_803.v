(* RRBA7_803.v — 14 machine-checked BB(7) RRBA proofs (shard 803) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_803_00 : ~halts (TM_from_str "1RB---_0LC0RF_0LG1LD_0RE1LB_1LF1RF_1LG1RE_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_803_01 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0RE_1LA0LF_1LB1RC_0LG---_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_803_02 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LB1RA_0RF1LE_1RD0LA_1RG---_0RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_803_03 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0RE0LF_---1LC_0LA1LG_0LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_803_04 : ~halts (TM_from_str "1RB0RE_1RC1LE_1RD1RF_1LB1LA_0RG0LD_1RC1RA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_803_05 : ~halts (TM_from_str "1RB1LC_0LC0LE_1RD1LD_1LA0RF_1LC1LB_---1RG_1RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_803_06 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RE_1RB0LF_1RC1RG_0RF1LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_803_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0RD_1RF1RC_1LB1LG_---1RA_1LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_803_08 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1RC_1LE1LB_0LA1LD_1LG1LE_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_803_09 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RF_1LE0LD_0RC0LA_1LD1RB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_803_10 : ~halts (TM_from_str "1RB1RE_1LC1LC_0LD0LB_1RE1LE_1LF0RG_0RG1LD_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_803_11 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LD1LA_0LG1RE_0LF1RB_0LA1LF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_803_12 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LD_1LF1LE_1LD0RB_1LG1LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_803_13 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD---_0LB0RA_1LB1LF_0RC1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
