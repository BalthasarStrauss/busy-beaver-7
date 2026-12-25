(* RRBA7_1150.v — 5 machine-checked BB(7) RRBA proofs (shard 1150) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1150_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD1LF_1LA1LE_1RF0LG_1RB0LC_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1150_01 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RG_1LE0LD_1RF1LD_1RA0RF_1RB1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1150_02 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LF0LD_1RE1LA_0RE1RF_0RG---_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1150_03 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD1RA_1RE1LD_1LA0RB_---1LG_1LE0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1150_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LF0LD_1RA0LC_0RF---_1LD0RC_0RD1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
