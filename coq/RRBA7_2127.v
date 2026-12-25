(* RRBA7_2127.v — 5 machine-checked BB(7) RRBA proofs (shard 2127) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2127_00 : ~halts (TM_from_str "1RB---_0RC---_1LD0RB_1RE0LD_1RF1LE_1LE1RG_1RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2127_01 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LF1LD_0LE0LC_1RA1LG_1LE---_1RE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2127_02 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LE1LD_1LB0LG_1LF---_1RA1RF_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2127_03 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LG1LA_0RE1RB_0RG1LF_0LD---_1RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2127_04 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LE1LD_1LB0LF_1RC---_1RG0LD_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
