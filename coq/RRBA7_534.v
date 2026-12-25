(* RRBA7_534.v — 5 machine-checked BB(7) RRBA proofs (shard 534) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_534_00 : ~halts (TM_from_str "1RB---_0LC1LF_1RD0LB_1LE0RD_1LB1RE_1LG1LC_0RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_534_01 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RA_0LG0LB_0RF0RC_1RF1RB_0LD1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_534_02 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RE0LD_0RB---_1LA1RE_1LE0LG_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_534_03 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1RE1LD_1RA1RF_0RB0RE_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_534_04 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0LB_1RE1RA_1RF1RG_0LA1LF_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
