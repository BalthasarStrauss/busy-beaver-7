(* RRBA7_986.v — 5 machine-checked BB(7) RRBA proofs (shard 986) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_986_00 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RA0LD_0LB0RF_1RC0RG_1LB---_0RE1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_986_01 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA1LD_0RE0LC_1RD1RF_1RB---_0LD1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_986_02 : ~halts (TM_from_str "1RB1LC_0RC1RA_0LD1LE_1LB0LC_0RF0LG_0RA0LE_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_986_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD0LC_1LE1LG_1RF0RB_1LC0LA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_986_04 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RG_1RF0LE_1RD0LD_1LB1RE_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
