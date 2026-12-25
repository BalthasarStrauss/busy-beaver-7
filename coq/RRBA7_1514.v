(* RRBA7_1514.v — 5 machine-checked BB(7) RRBA proofs (shard 1514) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1514_00 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RD_1LE1RC_1LF0RD_1RD0LA_1LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1514_01 : ~halts (TM_from_str "1RB0LD_1LC0RG_0RA1LD_0LE---_0LF0RG_0RC1LB_0RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1514_02 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1LF_1RB1LE_1LG0LD_0LA0RE_1LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1514_03 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LE1LA_---0LB_1RF0LF_0RG0RF_1LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1514_04 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0RD_0RC0LE_1LF0RE_0LG1LC_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
