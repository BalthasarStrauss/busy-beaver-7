(* RRBA7_357.v — 10 machine-checked BB(7) RRBA proofs (shard 357) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_357_00 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LC1LA_1LG0RB_0RF1RB_1RE0LD_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_357_01 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RG_1RE0LF_1LB0LE_0LA1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_357_02 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_1LE1LG_0RA0LC_0RE1RG_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_357_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RA0LD_1LE0LF_1RA0LC_0RG0RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_357_04 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD1RC_1LF1LE_1LA0LD_0RC0LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_357_05 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RD0RC_1RE1RA_0LF1RD_0LD0LB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_357_06 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RB_1LE1LF_0LF1RA_0RG0LG_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_357_07 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LF1LB_1RA1RG_1RE0RE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_357_08 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD1RF_0RE---_1LF0RC_1LB1RB_0RC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_357_09 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA---_1LE1RG_0RA1LF_1RG0LE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
