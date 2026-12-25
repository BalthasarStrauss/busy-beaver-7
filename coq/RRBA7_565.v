(* RRBA7_565.v — 5 machine-checked BB(7) RRBA proofs (shard 565) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_565_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE0RG_1RA0RF_0RD1RE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_565_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE0RF_1RA0RB_0LC0RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_565_02 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RD_0LA0RD_1LF0LG_1LA0LD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_565_03 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RD0LC_1LE---_1LA0RD_1RA0RG_1RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_565_04 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LF_1LE1RB_1LB0LE_0LB0RG_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
