(* RRBA7_296.v — 15 machine-checked BB(7) RRBA proofs (shard 296) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_296_00 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD1LG_0RG1LE_---0LF_1RB1LC_0LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_01 : ~halts (TM_from_str "1RB1RC_1LC1LF_1LD0RA_1RC0LE_1LB1LG_0RC1RD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_02 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RG1LA_0LG1LE_1LF1LC_0RE---_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_03 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_0LF0LB_0RA---_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_04 : ~halts (TM_from_str "1RB1LF_0RC0RG_0LD0RE_1RE0LB_1RF0LE_1LD0RA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_05 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD1LE_1LC1RD_0LF1LG_0LA---_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_06 : ~halts (TM_from_str "1RB1RA_0RC0RF_0LD0LE_1LE0LA_0RA1LD_0RG1LC_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_07 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LD0RE_1LF1LC_0LD1RC_1LG0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_08 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0RA_1LE1LB_0LA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_1LE1LG_1LA0RA_0RE1RC_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LE0RB_1RC1RG_1LB1LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_11 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_1LG0LC_0RF0RE_---0RB_1RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_12 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0RD_1LE1RD_0RC1LF_0LA1LB_1RE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_13 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RF_0LA0RB_0RC1LA_0LG---_1LE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_296_14 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1LC_0LE0LF_1RF0RB_1RD1RA_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
