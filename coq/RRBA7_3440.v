(* RRBA7_3440.v — 5 machine-checked BB(7) RRBA proofs (shard 3440) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3440_00 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RG0LD_0LE1LC_0LF---_1RA0LD_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3440_01 : ~halts (TM_from_str "1RB1RF_0RC1RG_1RD1LC_1LE0LB_1RA0LD_0RC0RE_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3440_02 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RG_1RE1RG_1LF0RA_0LA1LE_1RC0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3440_03 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RA_1LE1LD_0RA0LG_---1RE_0LD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3440_04 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RA_0LE1LE_1LB0LF_0LC---_0RC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
