(* RRBA7_737.v — 5 machine-checked BB(7) RRBA proofs (shard 737) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_737_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF1LD_1LE0LE_0RB1LA_1RD0LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_737_01 : ~halts (TM_from_str "1RB1LF_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA1LG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_737_02 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0LF_1RA0LD_0RF1RC_0RB1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_737_03 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1RF_0LE0LD_1RE0RC_1RG1LB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_737_04 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LD0LC_1RE0RB_1RD0RF_1RG---_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
