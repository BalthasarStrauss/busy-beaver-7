(* RRBA7_616.v — 18 machine-checked BB(7) RRBA proofs (shard 616) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_616_00 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RG0LD_0RE1LB_1RF---_1RA0LC_1RD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LD1LC_1LA1RE_---0LA_1RA0LG_0RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RA_1LA---_1RA1LG_1LC0LA_0LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_03 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD0RF_1RG1LE_0RC0LB_1RD1RA_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_04 : ~halts (TM_from_str "1RB0LG_1RC1LC_0RD1LE_1LB1RD_0LF0LB_0RF0LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_05 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LB1RD_1RE0LB_1RC1RG_1RC0LA_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_06 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RC0LD_0RA1LE_1LG0LC_---1RG_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_07 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LD0RC_0RB0LA_1RF---_1RC0LD_1LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_08 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_0RC1RB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_09 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LE1LA_---0LC_1LF0RF_1RG0RF_1LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_10 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RD1RC_1LE1LA_0RD1LD_0LG0LD_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LB_1LE1RF_1RA1LF_0RA0LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_12 : ~halts (TM_from_str "1RB1LF_0LC1LD_1LE0RD_0RC1RD_1LA0LB_0LC0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_13 : ~halts (TM_from_str "1RB---_1LC1LF_0LF0RD_1LE1RD_0LA1LB_1RG0LE_1LG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LG_0RG1RB_0LC0RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_15 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LD_1LE1LG_0LF1LA_1RD---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_16 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RE_1LG1LB_0LD1RF_1RA0RC_0LB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_616_17 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RG_0LE1LA_1RF1RF_0RE0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
