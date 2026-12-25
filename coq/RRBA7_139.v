(* RRBA7_139.v — 5 machine-checked BB(7) RRBA proofs (shard 139) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_139_00 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RB_1LA0LD_1RF0RB_1LB0RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_139_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LE0RF_0LA1RG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_139_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD0LF_1RE1LF_1LF1LG_1LA0LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_139_03 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RD0LC_1RA0RA_1RA1LF_1LG1LB_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_139_04 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RF_0LD1LE_1RA1LE_0RC0RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
