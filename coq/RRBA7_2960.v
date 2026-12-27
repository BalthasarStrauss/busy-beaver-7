(* RRBA7_2960.v — 5 machine-checked BB(7) RRBA proofs (shard 2960) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2960_00 : ~halts (TM_from_str "1RB1LB_1LA1LC_0LG0RD_1RB1RE_---1RF_0RD0LA_1LB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2960_01 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RC1LA_1RE1LB_0LD0RF_0RB1RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2960_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1RE_1RE1LD_1RC0RA_0RG0RA_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2960_03 : ~halts (TM_from_str "1RB1LD_1RC0LD_0RD0RE_1LB0LA_0LD0RF_0RG---_1LE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2960_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LG0LA_0RE0RF_0LA1RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
