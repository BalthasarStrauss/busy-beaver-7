(* RRBA7_639.v — 10 machine-checked BB(7) RRBA proofs (shard 639) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_639_00 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RF1LD_1LE0RG_1LF0LB_0RA1LD_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_639_01 : ~halts (TM_from_str "1RB---_0LC1RC_1RA0LD_0RE1LF_0RB1RD_1RB0LG_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_639_02 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RB1LD_1LE1LF_1RA0LB_1RG0LG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_639_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0RB_1LE---_1RE0RF_0LF0LG_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_639_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0RE1LE_0RF0LA_1RB0LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_639_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LG1LD_0RB1LA_1RF1RB_0RD0LC_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_639_06 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0RA_0RE0RG_1RF---_1LA0LG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_639_07 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD1RG_1RA0LE_0RA0LF_1LG0RF_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_639_08 : ~halts (TM_from_str "1RB1LE_0RC1RE_1RD1RB_1LA0LF_1RC0LD_---0LG_0RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_639_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1RE0RB_1LF---_0RC1LA_1LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
