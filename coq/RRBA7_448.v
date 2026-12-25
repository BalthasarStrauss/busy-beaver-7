(* RRBA7_448.v — 11 machine-checked BB(7) RRBA proofs (shard 448) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_448_00 : ~halts (TM_from_str "1RB1RA_1LC1LA_1LG0LD_1RE1LF_0RA---_1RG0LC_0RE0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_448_01 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_0LD1RC_1LG0LD_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_448_02 : ~halts (TM_from_str "1RB1RA_0LC0RA_0RD1LD_1LE0LD_0LF0LB_0RF1LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_448_03 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1RG_0LE0LF_---1LF_0LA1LD_1RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_448_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1RD_0RC0RB_0LF1RA_---0LG_1LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_448_05 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD1RC_0LA0LE_0LF0RF_1LG---_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_448_06 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD0RD_0RE1LA_1LA1RE_0LG1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_448_07 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD1LE_1RE0RB_1LG0LF_---1LC_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_448_08 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RA1LA_0LC0LE_1LF0RA_---0LC_0RE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_448_09 : ~halts (TM_from_str "1RB1RA_1LC1LA_1LG0LD_1LE1LF_1RE0RA_0RE0LC_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_448_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LB1RE_1LF---_1LG0LC_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
