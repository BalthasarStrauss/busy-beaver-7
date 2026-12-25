(* RRBA7_619.v — 14 machine-checked BB(7) RRBA proofs (shard 619) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_619_00 : ~halts (TM_from_str "1RB0LE_1LC0LF_0LG1LD_0LE---_1RF0RB_0RA0RF_1LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_619_01 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1LG_1RB1LA_1LC1RE_0RB---_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_619_02 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_0LC0LE_1LF0RE_0RA0LC_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_619_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RD_1RE0LF_0RA1RC_1LB1LG_0LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_619_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RE0RF_1RB0LG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_619_05 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_1LF0LB_0RE---_1RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_619_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD0LC_0LE0RB_1LF---_1LC1LG_1RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_619_07 : ~halts (TM_from_str "1RB0LF_1RC1LC_1LD1RA_1RB1LE_0LG0RB_0RA1LF_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_619_08 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LE0RD_0LF1RC_0LA1LC_1LG---_1LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_619_09 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LF1LD_1RD1LE_---0LC_0RG1LF_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_619_10 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA1RB_1RE0RG_1RC0LA_0RF1LE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_619_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_0LC0RE_1LF0LG_0RC1LA_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_619_12 : ~halts (TM_from_str "1RB1RC_1RC1RA_1LD1RG_1RF0LE_1LF0RF_0LC0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_619_13 : ~halts (TM_from_str "1RB1RB_0LC1RG_1LC0LD_1LE1LG_1LF1LA_1LA---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
