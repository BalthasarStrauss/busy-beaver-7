(* RRBA7_2974.v — 5 machine-checked BB(7) RRBA proofs (shard 2974) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2974_00 : ~halts (TM_from_str "1RB1RG_0LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2974_01 : ~halts (TM_from_str "1RB1RG_0RC1RA_0LD1RD_1LE0LF_0RF0LE_1LC0RA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2974_02 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1RD_1LG0LB_0RF1RC_1LB1LA_0RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2974_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_1LE0RD_0LA0LG_0LF0RB_0LB1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2974_04 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LE0LD_1RF1LD_---0RG_1RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
