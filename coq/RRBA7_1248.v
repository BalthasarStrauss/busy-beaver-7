(* RRBA7_1248.v — 5 machine-checked BB(7) RRBA proofs (shard 1248) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1248_00 : ~halts (TM_from_str "1RB---_1LC1RD_1LD0LC_1RE1LD_1RG1RF_1LG0RE_1RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1248_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB0RE_1RA0RE_1RF---_0RC1LG_0LF0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1248_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_0RD0LA_1RE1LG_1LF0LA_1LA1LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1248_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RC_1RE1LE_0LA0LD_1LA1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1248_04 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LG0RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
