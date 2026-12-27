(* RRBA7_2320.v — 5 machine-checked BB(7) RRBA proofs (shard 2320) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2320_00 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LE1LA_0RB1LA_1LE1RF_---0RG_0RE1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2320_01 : ~halts (TM_from_str "1RB1RC_0LA0RA_0RD0LE_1LE1RG_0LF---_0RB0LG_1RF0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2320_02 : ~halts (TM_from_str "1RB1RF_1LC1RC_0LD1RC_1LA1LE_1LG0RA_0RB---_1LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2320_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LF1LE_1RE0LA_1LG---_1LA1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2320_04 : ~halts (TM_from_str "1RB1LF_0LC1RB_---0RD_1RE0LG_1LA1LB_1RD0LB_0LA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
