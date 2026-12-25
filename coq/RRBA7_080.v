(* RRBA7_080.v — 5 machine-checked BB(7) RRBA proofs (shard 80) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_080_00 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LE0RD_0RA1RC_0LA1LF_0LG---_0RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_080_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_---1LD_1LA0RD_0LG1LF_0LA0RE_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_080_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LG1LD_1RA0LC_---0RA_1RG1RB_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_080_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RA1RD_1LA0LE_0LB1LA_0RG---_0RC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_080_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1LD_0RD0RA_1LA1LG_0LF1RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
