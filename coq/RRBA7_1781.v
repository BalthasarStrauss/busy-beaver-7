(* RRBA7_1781.v — 5 machine-checked BB(7) RRBA proofs (shard 1781) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1781_00 : ~halts (TM_from_str "1RB---_0LC0RA_1RD0RB_1RE0LG_0LF1LC_1LB1LD_1LE0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1781_01 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD1RB_1LE1RE_0RF1LE_---1LG_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1781_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LG0LD_1LE1LF_1RA0LB_0RE0LD_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1781_03 : ~halts (TM_from_str "1RB1RE_1RC0RB_0LC0LD_1LE1LD_1LF0RE_1LA0LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1781_04 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LC_1RB0RF_1LE0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
