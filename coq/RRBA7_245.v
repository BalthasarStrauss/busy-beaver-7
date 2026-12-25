(* RRBA7_245.v — 20 machine-checked BB(7) RRBA proofs (shard 245) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_245_00 : ~halts (TM_from_str "1RB1RC_1LC1RE_0RB1LD_0LC0LG_0RA0LF_1LA0RG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_01 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_02 : ~halts (TM_from_str "1RB0RC_1LA1RG_---1RD_1LE0RD_1LG1LF_1RD0LC_0LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_03 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RG_1LE1RE_1RA0LF_0LC1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_04 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_0LB0RG_0RA0RE_1LE0RC_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_05 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1LB_0RA0LE_0LF0LB_1RA0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_06 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0RE---_0LE0LF_0LG1RC_1LE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_1LC0LE_1RA1LD_0LF0RG_0LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_08 : ~halts (TM_from_str "1RB0RF_0LC1RG_0RA1LD_0LE0LB_0LF0RF_1RC1LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_09 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LE0RD_1RC1LB_1RF1RB_---0RE_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_10 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD0RD_1LA---_1LG0RF_0LE1RA_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_11 : ~halts (TM_from_str "1RB0RD_0RC---_1LB1LD_0RE1LF_1LD1RE_0LD0LG_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_12 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RA0LD_1RE0LG_1RF0LG_1RB1RD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_13 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RF_1LE0RB_0RC1LA_1LE1RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_14 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_1RG0LE_1LB1LF_1LB---_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_15 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_0LA1LF_0RF1LG_1LB0LE_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_16 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RB1LD_1RA0LC_1LC0RF_1RG---_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_17 : ~halts (TM_from_str "1RB1RF_0RC1LB_0LD1LG_1LE---_1RF0LC_1RA0LB_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_18 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RA_1LE1RG_0RD1LA_---1LE_0RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_245_19 : ~halts (TM_from_str "1RB1RA_1LC1RA_---0LD_1LE1LF_1RE0RA_0RE0LG_1LC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
