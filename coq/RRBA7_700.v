(* RRBA7_700.v — 5 machine-checked BB(7) RRBA proofs (shard 700) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_700_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_---0LD_1LA1LF_1RB0RG_0RC1LB_0LD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_700_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD1LC_1RE1LB_0RA0RE_---1RD_1LC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_700_02 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF0LD_1RA0LC_0RD1RE_1LD1LG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_700_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0LB1LD_1RF0LD_0RA0RB_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_700_04 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RC_1LA0RB_1LA1LB_1LG0LA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
