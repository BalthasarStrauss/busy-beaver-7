(* RRBA7_937.v — 5 machine-checked BB(7) RRBA proofs (shard 937) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_937_00 : ~halts (TM_from_str "1RB1RB_1RC1LE_0RD0RC_1RE1RA_1LF1RG_0LB1LF_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_937_01 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1LG_1LA1LF_0RD---_1RG0LB_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_937_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA0LD_0LC0LF_1RA---_1LF0LC_1LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_937_03 : ~halts (TM_from_str "1RB1LD_0LC0RG_---0RD_1RE0RA_1LF0LF_1LA1LE_0RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_937_04 : ~halts (TM_from_str "1RB1LD_0RC1LD_0LD1RE_0LA1LD_0RF0RG_1RA0RB_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
