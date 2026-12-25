(* RRBA7_903.v — 5 machine-checked BB(7) RRBA proofs (shard 903) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_903_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1LE_1LG1LE_0RF0LF_1LD0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_903_01 : ~halts (TM_from_str "1RB0LG_0RC1RD_0RD1RD_1LE1RA_1LF1LA_0LB---_0RF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_903_02 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB0LD_1LA1LG_0LF0RB_0LC1RC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_903_03 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LA0LD_0RE1LB_1RA0LC_1RG0RC_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_903_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0LB1LA_0LF0RD_1RA0RE_1LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
