(* RRBA7_2945.v — 5 machine-checked BB(7) RRBA proofs (shard 2945) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2945_00 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD0LC_0LE0LG_1RA0LF_1RA0RF_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2945_01 : ~halts (TM_from_str "1RB1RG_1LC---_0LA1LD_1LE0LE_1LF0LE_0RF0RA_1RC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2945_02 : ~halts (TM_from_str "1RB---_0LC1LB_1RG1LD_0LE0RB_0LF1LC_1RA1LA_0RD1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2945_03 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD0LE_1LA1RB_0RF0RE_1RG0RC_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2945_04 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0RG0LE_1LA0RB_0LD0LC_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
