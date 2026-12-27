(* RRBA7_2975.v — 5 machine-checked BB(7) RRBA proofs (shard 2975) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2975_00 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RA1LC_1LA1LC_1RF1RD_1RA1RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2975_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RF_1LE0LA_0RC0RG_0LE---_1RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2975_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RB_1LE0LD_1LF0LB_1LB---_1RB1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2975_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LA0LD_0LB---_1LB0RF_0RG0RB_1LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2975_04 : ~halts (TM_from_str "1RB0LE_1LC1RC_0RD1RC_0RB1LE_0LF1RB_1LG0LA_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
