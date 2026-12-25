(* RRBA7_779.v — 5 machine-checked BB(7) RRBA proofs (shard 779) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_779_00 : ~halts (TM_from_str "1RB0RA_1RC0RD_1RD---_1LE0LF_1RA0RF_1LD1LG_1LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_779_01 : ~halts (TM_from_str "1RB0LB_0LC0RA_1LA1LD_1RC0LE_1LF1RF_0RB0LG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_779_02 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE0LG_1LA0LF_1RC---_1LE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_779_03 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RF_0LA1LD_1RD0RG_1RE1RA_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_779_04 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD0RG_1RF0LE_---1LC_1RB1RD_0RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
