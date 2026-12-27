(* RRBA7_3367.v — 5 machine-checked BB(7) RRBA proofs (shard 3367) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3367_00 : ~halts (TM_from_str "1RB0LA_0RC0RB_0LD1RE_1LA1RD_1RF0RG_1LD1LB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3367_01 : ~halts (TM_from_str "1RB0LA_0RC0RD_1RD---_1LE0RB_1RA0LF_1LG0RG_0LE1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3367_02 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RF_1LE0RB_0RA1LE_0RD0LB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3367_03 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD1RF_1LG1LB_0LB0LC_1LA0RC_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3367_04 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RF1LD_1LE0LG_1LC1LB_0RA0RB_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
