(* RRBA7_2935.v — 5 machine-checked BB(7) RRBA proofs (shard 2935) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2935_00 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RG_1LE0RC_0LE0LF_1LG1LB_0LA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2935_01 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1LC_1LG1LE_0LC0RB_0RB1LA_1LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2935_02 : ~halts (TM_from_str "1RB0LA_1RC1LB_1RD1LA_1RE1RF_1LB0RD_0RG0RD_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2935_03 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1RG_1LA1LC_0RF---_1RD0RC_0RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2935_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1LC_1RA1RB_0LF0RF_0RG0RD_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
