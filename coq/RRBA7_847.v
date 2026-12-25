(* RRBA7_847.v — 5 machine-checked BB(7) RRBA proofs (shard 847) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_847_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1LF_1RB1LE_1LC0LD_0LG0RE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_847_01 : ~halts (TM_from_str "1RB0RE_1LC---_0LD0LD_1RE0LF_0RD1RD_1RA1LG_0LC1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_847_02 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_1LE1LF_0LG1LF_1RA0LB_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_847_03 : ~halts (TM_from_str "1RB0RA_0RC0RC_0LD1RA_1LE1LG_1LF1LD_0LA0LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_847_04 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA1LC_---0RE_0LF0RA_1RA1LG_1RD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
