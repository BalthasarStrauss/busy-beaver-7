(* RRBA7_982.v — 5 machine-checked BB(7) RRBA proofs (shard 982) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_982_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_1LF1RC_1LG1LE_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_982_01 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RG_0LE0LD_1RF0RB_1RF1LG_0LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_982_02 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD0RF_1RE0RE_0LA1LB_1RA0LG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_982_03 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE0LG_1LA1LF_1RD---_1LE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_982_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_1LG---_1LE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
