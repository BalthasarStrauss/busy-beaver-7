(* RRBA7_2934.v — 5 machine-checked BB(7) RRBA proofs (shard 2934) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2934_00 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RE_0RA0RF_0LA0LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2934_01 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD0LC_1RE0RB_1LA1LF_0LG0LE_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2934_02 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RD0RC_1LB1RG_0LF1RB_0LB---_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2934_03 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LA1RF_0LA1LE_0LG0RB_0RC1RC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2934_04 : ~halts (TM_from_str "1RB1RA_0LC0RC_0RA1RD_1LE---_1LC0LF_1LG1LE_0LC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
