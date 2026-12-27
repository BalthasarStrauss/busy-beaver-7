(* RRBA7_2994.v — 5 machine-checked BB(7) RRBA proofs (shard 2994) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2994_00 : ~halts (TM_from_str "1RB1RD_0RC0RF_1RD1LE_0LC1RA_1LF---_0RA0LG_1LF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2994_01 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LD1LC_0RA1LE_0RG1LF_---0LC_0LB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2994_02 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0LE_0LE0LG_1RA1LD_---0RA_0LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2994_03 : ~halts (TM_from_str "1RB1RG_1LC0LF_---1LD_0LE0LG_1RA1LD_1LG1RE_0RA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2994_04 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD0RF_1RE1LB_0RA0LD_0LF0RC_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
