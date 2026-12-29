(* RRBA7_3467.v — 5 machine-checked BB(7) RRBA proofs (shard 3467) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3467_00 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RF1RA_---0LE_1LF1LG_0RB1LF_0LA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3467_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3467_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1LA1LG_0RA1LF_0LA0LE_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3467_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RD1LA_1LE0RC_0LF---_1LG0RC_1RD0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3467_04 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0RF_0LA---_1LD0LC_1LD0RG_1LD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
