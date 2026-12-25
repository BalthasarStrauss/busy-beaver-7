(* RRBA7_422.v — 11 machine-checked BB(7) RRBA proofs (shard 422) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_422_00 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RF0LD_1LA0RE_1RC---_0RG1RF_0LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_422_01 : ~halts (TM_from_str "1RB0RE_0RC0RG_0LD1RA_1LE0LA_0RC0LF_0LB1LF_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_422_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_0RE0LA_0RF---_0RB0LG_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_422_03 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0LE_1LE1RD_0LF1LC_1LA0RB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_422_04 : ~halts (TM_from_str "1RB0LD_1LB1RC_0RF0LA_0LE1LC_1RA0RD_0RB0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_422_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG0RA_0LE0RC_1LA1LF_1RC---_1LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_422_06 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LA1LD_1LE1LG_0RB1LF_0RA1LE_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_422_07 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_0RA0RF_0RF1RC_0LB1RG_1LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_422_08 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LD_1LE1RA_1RG0LF_0LG1LE_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_422_09 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RB1RD_1RC0LE_0RF1LD_1RA1LD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_422_10 : ~halts (TM_from_str "1RB0RG_0LC1LF_1RD0LB_1RE---_0RA0LA_1LB1RA_1RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
