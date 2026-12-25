(* RRBA7_155.v — 5 machine-checked BB(7) RRBA proofs (shard 155) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_155_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_0LD1LA_1RF0RB_0LA0RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_155_01 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0LA_1RE0RB_1RF1RG_0LA---_1RC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_155_02 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD1RA_1RB1LE_0LE0LF_1LC1LG_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_155_03 : ~halts (TM_from_str "1RB1RG_1LC1RA_---1LD_1LE0LD_1LF1RF_0RG0LG_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_155_04 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1LB_1LE0RB_1LF0LA_1RD1LB_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
