(* RRBA7_1889.v — 5 machine-checked BB(7) RRBA proofs (shard 1889) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1889_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LE_1LC1RG_1LF---_1RB1LG_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1889_01 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1LG_1LA1LF_1RF1RB_1LC0LB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1889_02 : ~halts (TM_from_str "1RB---_1LC0LD_1RC1LB_1RE1RG_0RF1RF_1LG0RE_0LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1889_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LD_1RF0RA_0LF0RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1889_04 : ~halts (TM_from_str "1RB---_1RC1RB_0LD1RA_1RE1LD_1LG1RF_1RD0RE_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
