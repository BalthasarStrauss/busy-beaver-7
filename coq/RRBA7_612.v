(* RRBA7_612.v — 5 machine-checked BB(7) RRBA proofs (shard 612) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_612_00 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RD0LC_0RE1RF_1LB0RE_---1RA_0LA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_612_01 : ~halts (TM_from_str "1RB1LA_1LA1RC_1LD0RB_1RE0LD_1RF1RG_1LA0RD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_612_02 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD0RB_1RG0RF_1RA1RE_1RB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_612_03 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0RF_1RE1RD_1LF1RG_1LB0LF_1RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_612_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1RE1LG_1LF0LF_0RB1LA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
