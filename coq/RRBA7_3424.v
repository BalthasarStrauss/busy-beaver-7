(* RRBA7_3424.v — 18 machine-checked BB(7) RRBA proofs (shard 3424) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3424_00 : ~halts (TM_from_str "1RB0RD_1LC---_1RA1LD_1LE1LC_1RF1LG_1RG0RF_0LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_01 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RG_0LE0LA_0RB1LE_0LF0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_02 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA0LD_1LE1LA_1RF---_1RC1RE_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_03 : ~halts (TM_from_str "1RB---_0RC1RE_0LD1RF_0LE0LD_1RA0RF_1LD0RG_0LF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_04 : ~halts (TM_from_str "1RB0LC_0LA1LB_0RD0LG_1RE---_0RF0RC_1LA0RA_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD---_1LE0LD_1RF1LF_0LG0RB_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_06 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD0RG_1LE1RB_0LA0LE_0RG1LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_07 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG0LE_0RA0RF_1LC---_0RE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RA_---1LE_0RF0LA_1RG1RE_1LE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_09 : ~halts (TM_from_str "1RB0RE_0LC0LF_---0LD_1LE0LF_1RA1RG_1RG1LC_1RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LF0RB_0LA0RC_0LC---_1LG0LD_1RD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_11 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RA1LD_0RE0RB_1LC1RF_0RG0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_12 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RE1LD_1RA0LC_1RF1LB_---0RA_0RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_13 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD---_0LB0RA_1LF1RA_0RC1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_14 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LB1RA_0RF1LE_0LA0LA_1RG---_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_15 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RD_1LE1RF_0RD1LA_0RG0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_16 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RE1RB_1RE1RA_1LF1RC_0RE1LA_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3424_17 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RG0LD_1LE---_1LF0LB_0RA1LG_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
