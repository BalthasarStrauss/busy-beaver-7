(* RRBA7_594.v — 15 machine-checked BB(7) RRBA proofs (shard 594) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_594_00 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD0LF_1LA0LE_1LD0LF_0RF1LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LE1LD_1LB0LG_1LA---_1LG1RF_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_02 : ~halts (TM_from_str "1RB0RB_0RC1LG_1RD0LE_1LE1RC_0LA1LF_1LE1LB_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0RA_0LA0LE_1LF1RF_1LB0LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_04 : ~halts (TM_from_str "1RB---_1LB1RC_1LD0RC_1LE0RF_0LD1LF_1LA1LG_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_05 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_0LC1LE_0LF0RF_1RG1RB_0LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_06 : ~halts (TM_from_str "1RB1RA_1RC1RA_1LD0LG_0RE0LD_1LC0RF_0RA1RF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_07 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LA1LD_1RE0LG_1LD1LF_1LE0RB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_08 : ~halts (TM_from_str "1RB1RD_0LC1LF_1RD1LD_1RE0LB_---1RA_1LB0RG_0LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_09 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE0LD_0LB0LF_0LA1RA_1RF1LD_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RE_---1LE_0RC0RG_1RA0RG_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_11 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LE1LD_0LB0LF_1RF1LA_1RB---_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_12 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1RA_1LE1LF_1RC0LD_0RB0RE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_13 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RB0LD_1RE1LA_1RA0LD_0LE1RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_594_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1LB1LE_0LG0LF_---1RG_0LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
