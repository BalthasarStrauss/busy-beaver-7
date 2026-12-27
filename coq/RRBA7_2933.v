(* RRBA7_2933.v — 5 machine-checked BB(7) RRBA proofs (shard 2933) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2933_00 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LD0LC_0LE0RB_1LA0LF_0LG0RC_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2933_01 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LD0LE_0LG1RA_0RF0RG_1LC---_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2933_02 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LD1LC_1RE1LD_1RF0RA_---1RE_0RE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2933_03 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RF1LD_1RE0LE_0LA0RC_1LF0RA_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2933_04 : ~halts (TM_from_str "1RB0LF_1LC1RD_---0LD_1LE0RF_1LA1LA_1LG0RA_1RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
