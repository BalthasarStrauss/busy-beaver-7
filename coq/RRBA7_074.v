(* RRBA7_074.v — 5 machine-checked BB(7) RRBA proofs (shard 74) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_074_00 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RG_1LE0RG_1LF1RE_0LA0LF_0RB1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_074_01 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LC1RD_0RB0RA_1LF0RA_0LD1LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_074_02 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD0RF_1LA1RC_1LC1LB_1LG0RG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_074_03 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0RG_1LA1RC_1LF1LG_---1LB_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_074_04 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0LD_1LA0LF_0LD0LG_1LB0RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
