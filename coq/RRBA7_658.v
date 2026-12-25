(* RRBA7_658.v — 17 machine-checked BB(7) RRBA proofs (shard 658) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_658_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_0RB0RE_0LF1RA_---1RG_1LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_01 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LG_1LC0LF_1LC0LA_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_02 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD---_0LE0LF_0RB1LD_0RG1LG_1RB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_03 : ~halts (TM_from_str "1RB---_0RC1LF_1LC0LD_1LE0LG_0LA0RF_1RB1RG_1RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_04 : ~halts (TM_from_str "1RB---_0RC1RF_1LB1LD_1LE0RB_1RE1LF_0LG0RD_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_05 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0LG_1LA0LG_1LF1RE_---1LC_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_06 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0RA_1LE1LD_0LA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_07 : ~halts (TM_from_str "1RB1RA_1LC0LA_1RF1LD_1LA1LE_1LG0LC_0RA0RE_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_08 : ~halts (TM_from_str "1RB0LB_1LC1LE_---0LD_1LE1LG_1LF0RA_1RG1LD_1RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_09 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD1LA_1LE---_0RB0RC_1RE0LG_0RB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_10 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0RG_1RE0LC_1LF0RB_0LC0LG_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_11 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD1RF_---1LE_0LA1LB_0RA1RA_0LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_12 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD1LE_1RA0LE_0RA1LD_1LB1RG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_13 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD1LF_0LE---_1LG1LB_1RA1RG_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_14 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LG1RD_1LE0RB_1LF1LD_0RF1LA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_15 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LA0LD_1RE1LC_0RB---_1RG1RA_0RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_658_16 : ~halts (TM_from_str "1RB1RA_1RC1RF_1RD1RD_1LE1RG_0RD1LF_1RA0LE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
