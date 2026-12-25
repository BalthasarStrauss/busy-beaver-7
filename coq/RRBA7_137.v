(* RRBA7_137.v — 5 machine-checked BB(7) RRBA proofs (shard 137) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_137_00 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RC0RD_1LF1RE_1RD0RA_0LC0LF_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_137_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA1RF_1RA0RB_1LB1RG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_137_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LC0LD_1LE1LG_1LF0LD_1LG---_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_137_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LD_1RF0RA_1RA0RG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_137_04 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA1LD_1RD0RA_0RG1LB_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
