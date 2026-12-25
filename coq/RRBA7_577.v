(* RRBA7_577.v — 23 machine-checked BB(7) RRBA proofs (shard 577) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_577_00 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LF1LD_0LE0RD_0RA1LC_1RD1RE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_01 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LE1RD_0RB---_0RA0LF_1LA1LE_0LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1RB0RE_0LG0RA_1LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_03 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RE0LD_0LB1LA_1RE0RB_1LG0LC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_04 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0LA_0LE0RD_1LA0RB_1RE---_0LE0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_05 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LD_0RE1LG_1RA0LC_0LG---_1RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RE_1LE0RC_1RF1LG_1LC1RB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_07 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LF1LA_0RE0RG_0LB0RA_1RD1LB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0LD_0RB1LE_1LF0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_09 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LE0LC_1RA1LF_0RG1RB_1LF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_10 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1LD_0RB0LF_1RA1RF_0LB0LG_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_11 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LG1RD_1LA0RC_0LF---_0RF1RC_0LF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_12 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LA1LD_1RE1LG_0RB1LF_0RA1LE_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_13 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LF_0LE---_1RA1LC_1LE1LG_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_14 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RA0LD_0LB0LA_0LC1RF_0RG0RF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_15 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LC_1LE1LG_1LF---_1RB0LD_0RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_16 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LD1LB_1RE1LF_0RA0RC_1RG0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_17 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE0LB_1LA1RA_1RF1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_18 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RD_1LA0RA_0LF0RD_1RG0LD_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_19 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD0RF_1RG1LA_1LF0LD_0RG---_1RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_20 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LB1RG_1RB0LE_0RF1LD_1RA1LD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_21 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LD1LB_1LE1RG_1LF0RA_1LA1LD_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_577_22 : ~halts (TM_from_str "1RB0RF_1LC0RF_0RB1LD_1RE0LC_1RA1RD_1LD1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
