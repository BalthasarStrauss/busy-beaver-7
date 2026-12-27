(* RRBA7_2345.v — 5 machine-checked BB(7) RRBA proofs (shard 2345) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2345_00 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA0LG_0LD0LC_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2345_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_0RD1RC_1LD0LA_1LF0LB_---0RG_1RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2345_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC0LA_1LF1RA_0LF1LC_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2345_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_0LE0LF_1LF0RF_1RB1LA_1RB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2345_04 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LG_0LE0LB_0LA1LD_0LC0RG_0LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
