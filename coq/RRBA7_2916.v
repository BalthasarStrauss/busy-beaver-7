(* RRBA7_2916.v — 5 machine-checked BB(7) RRBA proofs (shard 2916) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2916_00 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1LC_1LE1RA_1LF1RE_1RD0LC_0RF0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2916_01 : ~halts (TM_from_str "1RB---_1LC0RF_0RA1LD_1RE1LG_1RB0LF_0LC1LE_1RC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2916_02 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LA_1LF0RA_1RB0RG_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2916_03 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0LB_---0RF_0RC0RE_1LD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2916_04 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LE_0LA0RG_1LF0LB_1LC0LD_1LF1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
