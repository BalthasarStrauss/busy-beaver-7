(* RRBA7_087.v — 5 machine-checked BB(7) RRBA proofs (shard 87) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_087_00 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1LG_0RD1LA_1LC1RE_0RB---_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_087_01 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD0RA_1LE1RG_1LC0LE_0RD---_1RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_087_02 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1LE_1LD0LA_0LD---_1LA1LF_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_087_03 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LC1LD_1LA0RB_1RF1RD_0LG0RD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_087_04 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1RA_1LB1LE_0RA1RG_0LD---_0LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
