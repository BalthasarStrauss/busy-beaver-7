(* RRBA7_018.v — 5 machine-checked BB(7) RRBA proofs (shard 18) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_018_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF0RG_1RE1LF_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_018_01 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF1RG_1LE1RG_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_018_02 : ~halts (TM_from_str "1RB---_1LC1RB_0RC0RD_1LE1RD_1LF0LC_0LG0LE_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_018_03 : ~halts (TM_from_str "1RB---_1LC1RC_0LD1RC_1LA1LE_1LG0RF_0RB1RF_1LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_018_04 : ~halts (TM_from_str "1RB---_1LC1RD_0RC0RB_1LE0RD_1LG1LF_1LA1LC_0LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
