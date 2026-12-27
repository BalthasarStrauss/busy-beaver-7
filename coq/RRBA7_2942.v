(* RRBA7_2942.v — 5 machine-checked BB(7) RRBA proofs (shard 2942) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2942_00 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LB1RA_0RG0LE_0LA1LE_0RD0LD_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2942_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RA_1LA0LE_1LC1LC_1LG1LD_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2942_02 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RE1LD_0LC0RA_1LB1RB_1RG1RA_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2942_03 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA1RG_---0RD_1LF1RA_0RC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2942_04 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0LE_1LF0LA_1RF0RG_0RE1LA_1LC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
