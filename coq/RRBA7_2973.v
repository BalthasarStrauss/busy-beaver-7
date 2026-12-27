(* RRBA7_2973.v — 5 machine-checked BB(7) RRBA proofs (shard 2973) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2973_00 : ~halts (TM_from_str "1RB1RA_1LB1RC_1LE0LD_1LG1LC_0LF0RA_1LG---_0RE1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2973_01 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LC_0RB1LC_1RF---_0RG0RD_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2973_02 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD1RG_0LE0LB_1LA0RF_1LC1RA_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2973_03 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD1LF_0RA0LG_0LC1RA_1LD---_1LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2973_04 : ~halts (TM_from_str "1RB1RF_0LC1RF_---1LD_0LE0RC_0RA1LG_0RA0LF_1LC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
