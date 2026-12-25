(* RRBA7_330.v — 11 machine-checked BB(7) RRBA proofs (shard 330) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_330_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1LF_0RD0LE_0RB1LG_1LB0LC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_330_01 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LF0LE_0RA0RD_0RG1LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_330_02 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RF1LA_1LE1LA_0LF---_0LB0RG_0RB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_330_03 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LD_1LB0RE_1RD0RA_---1RE_1LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_330_04 : ~halts (TM_from_str "1RB0LG_1LC0LB_0RD1LA_1LB0RE_1RF1LF_1RD---_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_330_05 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RB_1LB0LC_0LA0LF_1LG1RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_330_06 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD1RC_0LE0RB_1RG0LF_0LG---_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_330_07 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RE_1LC0LG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_330_08 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RE_1LG1LC_0LB0LF_0LD0RB_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_330_09 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG0RE_0LB0LF_1RA---_0LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_330_10 : ~halts (TM_from_str "1RB1RG_0LC0RA_---1RD_1LE1RG_1LA1LF_1LD1LG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
