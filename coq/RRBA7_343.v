(* RRBA7_343.v — 10 machine-checked BB(7) RRBA proofs (shard 343) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_343_00 : ~halts (TM_from_str "1RB1RA_1LC0LG_---0LD_0RE1LB_1LD1RF_1RE1RA_0LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_343_01 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RE1LA_1LG0LC_1RF0RB_---1RE_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_343_02 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1LD_0RE0LF_1RA1RF_0LB0LG_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_343_03 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LC0LD_---1LE_0LF1LA_1RG0RG_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_343_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LF_1LB0RA_---0RD_1LD1LC_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_343_05 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RD1RC_1LE0LF_1RG1LF_1LB1LA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_343_06 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LB1LD_1RD0RA_0LF0RD_1LD1LG_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_343_07 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD0LA_1LB0RA_1LC1LF_1LE0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_343_08 : ~halts (TM_from_str "1RB1RG_0LC1RA_---1LD_1LE1LB_1RF0LB_0RA0RB_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_343_09 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_1LE1RA_0LC1RB_---1LG_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
