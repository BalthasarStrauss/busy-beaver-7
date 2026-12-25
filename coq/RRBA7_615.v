(* RRBA7_615.v — 5 machine-checked BB(7) RRBA proofs (shard 615) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_615_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RB_1LE0LG_0LA1LC_1LC0LB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_615_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RD0LC_1LE0RD_0RC1RA_1RG0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_615_02 : ~halts (TM_from_str "1RB0LF_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA0LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_615_03 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD1LG_1RG1LE_1RD0LF_0LC---_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_615_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RF_0LC1LA_1LF1LG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
