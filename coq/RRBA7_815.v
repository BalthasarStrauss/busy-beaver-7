(* RRBA7_815.v — 5 machine-checked BB(7) RRBA proofs (shard 815) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_815_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_0RF0LA_1LE0RD_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_815_01 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD1RF_1LE0LE_0RG0LA_1RG---_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_815_02 : ~halts (TM_from_str "1RB0RE_1LB0RC_1LG0LD_1RE1LC_1RF0RA_1LD1LB_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_815_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RG_0RF1RC_1LB---_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_815_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LA0LF_1LG0RF_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
