(* RRBA7_437.v — 5 machine-checked BB(7) RRBA proofs (shard 437) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_437_00 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RA1LC_0RG1RE_1LF0RA_1RD0LF_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_437_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1RC_1RE0LD_0RB1RA_0RG0RA_0RB1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_437_02 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1RG_0RE1RB_1LF1RD_0LB0LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_437_03 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD1RA_1LF0LA_1LC---_0RB0LA_0RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_437_04 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RF1LD_1LE---_1LA1LG_1LE1RF_0LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
