(* RRBA7_380.v — 5 machine-checked BB(7) RRBA proofs (shard 380) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_380_00 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0LC_1RB0LC_1RF0RB_0RA1RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_380_01 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_1LA---_1LC0RF_1RG1RA_0LC1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_380_02 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LD1RA_0RE0LD_1LA0RF_0LD0RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_380_03 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RB_0LA1RE_1LF---_1LA1LF_0RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_380_04 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD---_1RG0LE_0RG1RF_1LD1RC_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
