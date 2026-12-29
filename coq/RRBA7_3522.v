(* RRBA7_3522.v — 5 machine-checked BB(7) RRBA proofs (shard 3522) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3522_00 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA0RD_0RB1RC_1LC1RF_1LB0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3522_01 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD0RA_1LC0RE_1LF1RA_0LD1LD_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3522_02 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0LE_1LE1RA_1LG0LF_0RD0LF_1RD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3522_03 : ~halts (TM_from_str "1RB1LD_1LC1RG_---1LD_1LE1LB_1RF1LF_1RB1RF_0RF0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3522_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE1LD_0LC0LG_1LA0LA_0RB0LA_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
