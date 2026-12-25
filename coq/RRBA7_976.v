(* RRBA7_976.v — 5 machine-checked BB(7) RRBA proofs (shard 976) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_976_00 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LD1RA_1LE0LD_1RF1RE_0LB0RG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_976_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_1LD1RB_0RG0RE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_976_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RF_1LA1LD_1LC0LE_1RG0LA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_976_03 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RF0LD_1RE1LC_1LF---_1LA1RF_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_976_04 : ~halts (TM_from_str "1RB0LA_1RC1RB_0LD0RG_1RE1LD_1LA1RF_1RD0RE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
