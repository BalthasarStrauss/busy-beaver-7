(* RRBA7_2312.v — 5 machine-checked BB(7) RRBA proofs (shard 2312) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2312_00 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LD1LF_1LE1LE_0LA0LC_0RB0LG_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2312_01 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LF_0RG0RD_0RE1RA_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2312_02 : ~halts (TM_from_str "1RB0RC_0RC1RE_0RD1LG_0RE0LF_1LF0RB_1LC0LA_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2312_03 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LF1LD_0LE0RB_1RD1LC_1LA1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2312_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RA0LE_0LF0LA_1RE1RC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
