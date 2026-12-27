(* RRBA7_2953.v — 5 machine-checked BB(7) RRBA proofs (shard 2953) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2953_00 : ~halts (TM_from_str "1RB1LC_1RC0RA_0LD1RC_1LE1LD_0RB0RF_---1RG_0RF1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2953_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_0LE0LA_1LA0RG_0RE---_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2953_02 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RB0LD_1LE0LD_0LB0LG_1RB0RA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2953_03 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LD0RA_1LF1LE_0LD---_1RG1LB_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2953_04 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RA1LA_0RG1LB_1RF0RE_0RD1RB_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
