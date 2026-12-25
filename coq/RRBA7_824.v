(* RRBA7_824.v — 5 machine-checked BB(7) RRBA proofs (shard 824) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_824_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RA0LD_1LE0LG_0LB1LF_0LD1RA_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_824_01 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RF_1RE0RA_1LC0LE_0LE1LD_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_824_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD---_0RA0RG_1LA0LE_1LD1RF_0RF1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_824_03 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RF_0LA---_1RC0LF_1LG0RB_1LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_824_04 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF0RE_1LA0LD_---0LG_0LE1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
