(* RRBA7_814.v — 5 machine-checked BB(7) RRBA proofs (shard 814) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_814_00 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LA1RE_---0LA_0RC1RF_0RE1RB_0LF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_814_01 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LG_1RE0RD_1LE1RF_1LG1RB_0RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_814_02 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD1RF_1LD1RA_1LB0LE_1RG0RC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_814_03 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD0LC_0RA0RF_1RD1RG_1RE1LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_814_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1RD_1RB1LE_---1LA_0RB1LA_1LF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
