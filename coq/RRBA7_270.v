(* RRBA7_270.v — 5 machine-checked BB(7) RRBA proofs (shard 270) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_270_00 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LE0LD_1LB1LD_1LF---_0RA0LG_0LE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_270_01 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0LE_1RE0RF_1LC0RD_1RG0LG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_270_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LD_1LC0RE_---1RF_0RB0LC_1LD1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_270_03 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LD1RE_1RC1LB_1RF0RC_1LA0RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_270_04 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1LA_1LE---_1LA1LF_1RA0LD_0LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
