(* RRBA7_3346.v — 5 machine-checked BB(7) RRBA proofs (shard 3346) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3346_00 : ~halts (TM_from_str "1RB---_1RC0RG_0LC0LD_1LA1LE_0LF1RF_0RD1LD_1RB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3346_01 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RG_1LE0LD_1RF1LD_1RA0RF_1RA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3346_02 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0RG_1LG---_0LB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3346_03 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LA_1LE1LG_1RB1RF_---1LD_1RA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3346_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_0LB1LF_1RB1RD_0LG1RE_1LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
