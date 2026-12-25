(* RRBA7_440.v — 10 machine-checked BB(7) RRBA proofs (shard 440) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_440_00 : ~halts (TM_from_str "1RB0RC_1LA1RB_0RB1LD_1LE---_1RA1LF_1LC0LG_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_440_01 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_1LE1RG_0LC1LF_0LG0LF_0RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_440_02 : ~halts (TM_from_str "1RB0LC_1LB1RA_0LG1LD_1LE1LF_0LF---_0RA1LA_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_440_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RD0LD_1LA1LF_1RB1RA_0LG0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_440_04 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1LE0RE_0LF0RE_1LA1RA_1LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_440_05 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_1LA1LC_0LC0RA_1RG0LE_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_440_06 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LD0LB_1RE0RA_1LF0RF_1RB0LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_440_07 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RA_1LE1LF_1RC0LD_0RG0RE_0RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_440_08 : ~halts (TM_from_str "1RB0RC_0LC0RD_1LA1LB_1LE0RG_1LF0RG_1LA1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_440_09 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0LD_0RC---_1LF0RB_1LG0RG_1LC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
