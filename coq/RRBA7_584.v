(* RRBA7_584.v — 17 machine-checked BB(7) RRBA proofs (shard 584) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_584_00 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_1LA0LE_0LC0RA_1RG---_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF1LD_1LA1LB_0LF0LD_0RA1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LE0LD_1LE1LF_1LA0RA_---0LG_1LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_03 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RD1LC_---0RA_1LF1RE_1LG1LB_1RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE0LD_0LB0LA_0LD0RF_0RG1RC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_05 : ~halts (TM_from_str "1RB1LC_1RC1RA_0RD1RF_0LE1RG_1LC1LA_1LE0LE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD0LD_0RE1LA_1RA---_1LE0LC_0LE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_07 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RA0LD_0RD1LE_1LB0LC_---1RG_0LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_08 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD0RB_1LB0LA_0LG0LF_1LE1RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_09 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_1LE1LF_1RF0LG_1LE0RA_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_10 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RA_1RA0LE_0RB0LF_0RC1RC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_11 : ~halts (TM_from_str "1RB---_1LC1LF_0LA1LD_1RE1LG_0LD1RF_1LB0RE_0RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_12 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA0RF_1RG0LF_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_13 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF1RD_1LA1RG_0LB1LA_1RD1RC_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_14 : ~halts (TM_from_str "1RB0RG_1LC---_1LD0LC_0LE1LF_1RC0RB_1RA1LC_0RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_15 : ~halts (TM_from_str "1RB1LC_1LC1LF_1LG0RD_---0RE_0LF1RC_1LA0LA_1RG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_584_16 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LD1RG_0LE1LA_1LF1RF_0RE0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
