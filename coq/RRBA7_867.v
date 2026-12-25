(* RRBA7_867.v — 5 machine-checked BB(7) RRBA proofs (shard 867) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_867_00 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1LG_1LE1RA_0LF1RF_0RB1LG_0LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_867_01 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RD1RC_0LE0RF_0LG1LB_1RD0LA_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_867_02 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD0RA_1LE0LD_1LA1LC_0RG1LA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_867_03 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1LF_0RA1RE_0RG0LC_1LE0LG_1LC1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_867_04 : ~halts (TM_from_str "1RB1LF_0LC0LD_1LC1LA_1RF1LE_1LD1LA_0RB0RG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
