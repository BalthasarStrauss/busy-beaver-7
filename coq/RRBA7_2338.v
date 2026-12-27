(* RRBA7_2338.v — 5 machine-checked BB(7) RRBA proofs (shard 2338) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2338_00 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD0LE_1LE1RF_0LA0RA_1RG0LC_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2338_01 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RA1RD_1LE---_0LC0LF_0LD0RF_0RB0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2338_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LE0LD_1RF1LG_1RA0RF_1LE0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2338_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1LA_0LA1LE_0LF0LC_0LG0LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2338_04 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LC0LD_1LE0LB_1RA1RC_1RG---_0RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
