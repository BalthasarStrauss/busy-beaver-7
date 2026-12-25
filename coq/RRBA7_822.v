(* RRBA7_822.v — 5 machine-checked BB(7) RRBA proofs (shard 822) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_822_00 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD1LC_0LE0RB_1RC1LF_---0LA_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_822_01 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0LD_1RC1LF_0RF1RG_1LB0RG_0LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_822_02 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RC_0LD0LE_1RF1LE_1RG1RA_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_822_03 : ~halts (TM_from_str "1RB1RE_1LC1LB_---0LD_0RE0LD_0RF1RF_1LG1RA_0LA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_822_04 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RC_1LE0RG_0RB1LB_0LE0LD_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
