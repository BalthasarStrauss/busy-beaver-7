(* RRBA7_280.v — 5 machine-checked BB(7) RRBA proofs (shard 280) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_280_00 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA1LD_1RD0RA_0RG0LA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_280_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_0RE1RC_1RA0LF_0LD1RF_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_280_02 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RF_0RA1LE_1LG1LA_0RC0RB_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_280_03 : ~halts (TM_from_str "1RB0RE_0RC1RF_1RD0RG_0LE0LF_1LA1LD_1LE0RB_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_280_04 : ~halts (TM_from_str "1RB1RB_1LA1RC_0RD1LA_1LE0RB_0LF0LE_1LA1LG_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
