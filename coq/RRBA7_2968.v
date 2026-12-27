(* RRBA7_2968.v — 5 machine-checked BB(7) RRBA proofs (shard 2968) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2968_00 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD1LC_0RA0RC_0RG1LF_0LD0LC_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2968_01 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD1LC_0RA0RC_0RG1LF_1RB0LC_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2968_02 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RG_0LA1LE_1LC0LF_1RA0LE_1RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2968_03 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LD0RB_1LE0LD_1RF1LD_1RG0RF_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2968_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_0LB1LF_1RB0RA_1RA---_1LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
