(* RRBA7_294.v — 22 machine-checked BB(7) RRBA proofs (shard 294) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_294_00 : ~halts (TM_from_str "1RB0LE_1RC1LF_0LD0RD_1LE1RD_1LB1LA_0LG0RC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_01 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_1RC1LE_0LA0LF_1LB1LG_0RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_02 : ~halts (TM_from_str "1RB0RE_0RC0LF_0RD0RB_1LD1LE_1RC---_1LF0LG_0LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_03 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LB1RD_1LE1RC_0RC0LF_0LA0RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_04 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD0LE_---1LE_1RF1LF_0RG0LC_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF0LD_1LE---_0LC1LD_1RB0RA_0LF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_06 : ~halts (TM_from_str "1RB0RF_1RC1LF_1RD1RF_1LE1RB_1RD0LB_0RA0RG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_07 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LF1LD_0LE1LG_1LB---_1RG0RG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_08 : ~halts (TM_from_str "1RB1LE_1LC0LA_1RE0LD_1LB0RF_---1RF_1RG0RB_0RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_09 : ~halts (TM_from_str "1RB0LB_1LC0LG_---0LD_1RE1LB_1RF0LF_1RB1RD_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_10 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LB1RC_1LE0LF_---0LF_0LA1LA_0RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_11 : ~halts (TM_from_str "1RB0RG_0LC1LF_1RD0LB_1RE---_0RA0LB_1LB1RA_1RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_12 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD---_0RB1LE_0LD0LF_0RG1LA_0RF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_13 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LA1LA_1RG0RE_0RB1LB_1LA1LC_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_14 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RF_1RC1LC_---0LB_1RB0RG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_15 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0LG_1RF---_1RF0RB_1RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_16 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_---1LE_1LD0LF_1LB1LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_17 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LD_1LA1LC_1RC0RA_1RF0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_18 : ~halts (TM_from_str "1RB1RA_0LC1LA_0RA1LD_1RC1LE_1LA0LF_0LG0LD_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_19 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LF_1LE0RC_0RA1LF_1RA0LG_1RF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_20 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD---_1LA0RA_0RF0RD_1LG0LF_1RD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_294_21 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1RA_1LB---_1LG1LF_1RG0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
