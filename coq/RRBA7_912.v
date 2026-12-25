(* RRBA7_912.v — 14 machine-checked BB(7) RRBA proofs (shard 912) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_912_00 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD1RE_0LA1LC_0LA0LF_---0RB_0RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_912_01 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD---_0LE1LF_1RA0LD_0RG0LE_1RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_912_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RF1LD_1RE0LC_0RG1RD_1RA---_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_912_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1RD0LA_0RF---_1RG0LG_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_912_04 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RF_1LA1LC_1RF1LG_0LE1RC_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_912_05 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1LB0LG_1RF0LF_0RD1RA_0RE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_912_06 : ~halts (TM_from_str "1RB1RB_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LG0LE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_912_07 : ~halts (TM_from_str "1RB1RG_1LC0LC_1LD1LB_1LE0RA_1LF0RA_1RG---_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_912_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LF1LA_0LC1RE_1LE0RB_0LA1LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_912_09 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RF_1RE0RB_0LC---_1LG0LB_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_912_10 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RE1LD_1RA0LC_1RF1LB_1RG0RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_912_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1RE0RG_1LF---_0RC1LA_1LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_912_12 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RF_0RB1LE_1RF0LD_1RA1RE_1LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_912_13 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB0RE_1LF1LB_1RA1RG_0RD0RE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
