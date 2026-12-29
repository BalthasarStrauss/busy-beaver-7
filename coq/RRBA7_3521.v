(* RRBA7_3521.v — 5 machine-checked BB(7) RRBA proofs (shard 3521) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3521_00 : ~halts (TM_from_str "1RB0RE_1LC0RB_1RF0LD_0LE1LC_0LC0RG_1RB1LE_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3521_01 : ~halts (TM_from_str "1RB0RF_0LC0RA_0LA1LD_1LE0LD_1LF0LC_1LG1RA_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3521_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RE_0RC1LC_1LA0LF_1LE1RG_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3521_03 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD0RA_1LE0LD_1RF1LD_1RA0RF_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3521_04 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LF1LD_0LE---_1LA1RA_0RA0LG_1LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
