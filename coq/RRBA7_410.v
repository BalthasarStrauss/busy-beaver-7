(* RRBA7_410.v — 10 machine-checked BB(7) RRBA proofs (shard 410) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_410_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RB_0LF0LA_1LC0LG_0RA---_1RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_410_01 : ~halts (TM_from_str "1RB0RC_1LB1RA_1LD0RG_0LE---_1LG0LF_1LD1LE_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_410_02 : ~halts (TM_from_str "1RB---_0RC1LC_0LD1RG_1LE1RB_0LF0LE_1LB1LA_0RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_410_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0LD_1LE0RC_1LF---_1LG0LC_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_410_04 : ~halts (TM_from_str "1RB1RE_1LC0LG_---1LD_0RA1LF_1LG1RF_1LB0RE_1LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_410_05 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD1RE_0LA0LE_0RF1LF_1LG0RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_410_06 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LD1RF_1LE0LD_0RC1LG_0LF0RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_410_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA1RF_1RG0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_410_08 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RA_1LC0RB_1LF1RG_0LF0LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_410_09 : ~halts (TM_from_str "1RB---_0LC1RF_1LE0LD_0RE0RE_1LA0LG_1LG0RB_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
