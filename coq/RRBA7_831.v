(* RRBA7_831.v — 5 machine-checked BB(7) RRBA proofs (shard 831) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_831_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_0LE0LA_0RF0LG_1LC---_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_831_01 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1LD_0RD1LA_0RF---_1RD0LG_0LF0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_831_02 : ~halts (TM_from_str "1RB---_1LC1RC_0LD1RC_0LA1LE_1LG0RF_0RB1RF_1LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_831_03 : ~halts (TM_from_str "1RB0LC_0LA1RG_1LD1RE_0LE1LC_0RF1RB_1RD0RE_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_831_04 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RE_0LA0RF_1RF1RG_0RD---_0LG0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
