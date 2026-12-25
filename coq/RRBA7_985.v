(* RRBA7_985.v — 5 machine-checked BB(7) RRBA proofs (shard 985) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_985_00 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0LC_0LE---_0RB0RF_1RG---_0RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_985_01 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD---_1LE0RD_1RG0LF_0LB0LE_1LA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_985_02 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LF0RD_---0RE_0LB1LA_1RA0LG_0LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_985_03 : ~halts (TM_from_str "1RB1LG_0LC1RA_0LE1LD_0LB0LF_1RF---_0RF1LA_1LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_985_04 : ~halts (TM_from_str "1RB1RD_0LC1RD_0LD1LC_0RA1LE_0LG0LF_1RD---_1RD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
