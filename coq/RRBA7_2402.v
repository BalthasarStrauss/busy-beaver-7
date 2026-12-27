(* RRBA7_2402.v — 5 machine-checked BB(7) RRBA proofs (shard 2402) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2402_00 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD1RA_0RC0LE_0LF1LG_1RD0LC_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2402_01 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD0RE_0LB0LF_1RC1RA_1LB0LF_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2402_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1LA1LG_0RA1LF_0LA1RA_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2402_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1RE0RA_1RG0LC_0LG---_1LE1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2402_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RA0LE_0LF0LA_1RC1RC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
