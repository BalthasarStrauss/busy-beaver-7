(* RRBA7_825.v — 5 machine-checked BB(7) RRBA proofs (shard 825) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_825_00 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RC_1LF0RB_0LA0RB_1LB0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_825_01 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD0LB_1LE0RB_1LA0LF_0LE0RC_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_825_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD0RC_0LE0LA_1LA---_1RG0LG_0RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_825_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD1LA_1LF1LE_---0LC_1RB1LA_1LC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_825_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA1LE_1RB0RF_0LD0LA_0RG---_0RD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
