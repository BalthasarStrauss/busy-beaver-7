(* RRBA7_654.v — 5 machine-checked BB(7) RRBA proofs (shard 654) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_654_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD1LB_0LE1LB_1LF0RD_0LA1LC_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_654_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LE_1LF1LE_0LC1LD_1RG1RC_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_654_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1LF_1RE1RG_0LA---_1LC0RA_1RC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_654_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1RD_1RG1LE_---1LA_0RB1LA_1LF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_654_04 : ~halts (TM_from_str "1RB0RB_0RC0RF_1LD0RG_0LE1RA_1LF1RE_0RD0LC_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
