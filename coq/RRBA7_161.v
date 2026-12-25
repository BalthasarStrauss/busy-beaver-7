(* RRBA7_161.v — 5 machine-checked BB(7) RRBA proofs (shard 161) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_161_00 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RD1LB_1RF1RA_1LC1RC_1RG0LC_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_161_01 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD0RB_1LE---_1RF0LA_1RD1LB_0RD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_161_02 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LF_0LE0LD_0RF0LC_0RA0RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_161_03 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE---_1LF0RE_1LG0LD_1LA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_161_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG0LD_1RE1LF_1LB---_1LA0LC_1LF1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
