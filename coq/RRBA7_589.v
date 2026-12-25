(* RRBA7_589.v — 13 machine-checked BB(7) RRBA proofs (shard 589) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_589_00 : ~halts (TM_from_str "1RB1LA_0LC1LB_1RF0RD_1LE0RC_1LC---_1RG0LA_1LB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_589_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LE_1LC1RC_0RF1LF_0RG0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_589_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RG_0RA0LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_589_03 : ~halts (TM_from_str "1RB0RG_0RC0LD_0LD1RF_0LE0LF_1RC1LC_1LE0RA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_589_04 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RD_0LA0LG_1LF0RE_0RB1LD_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_589_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE1LD_1LC1LE_0RF1RA_---0RG_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_589_06 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LF0RB_1LE0RA_0RB0LC_1LD1LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_589_07 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RF_1LE0LD_1LA1LG_1LD0RB_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_589_08 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LE1RC_0LA1LF_1LG1LB_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_589_09 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD1RF_0LE---_0LA1LF_1RA0RB_1LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_589_10 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RC1LD_0LF1RE_1LB0RD_1LG---_0LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_589_11 : ~halts (TM_from_str "1RB1LC_1LC1RB_0RB1LD_0LE0LG_0LF---_1RC0RC_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_589_12 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1LD_1RB1LB_1RD0RF_0LC0LE_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
