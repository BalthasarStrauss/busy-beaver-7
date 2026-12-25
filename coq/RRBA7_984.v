(* RRBA7_984.v — 5 machine-checked BB(7) RRBA proofs (shard 984) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_984_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_1RA1LF_0RC1RG_0RC0RD_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_984_01 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD0LG_1LE0LE_1LA1LF_1RB1RA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_984_02 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD0RF_1RE1RB_0LA1LB_1RA0LG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_984_03 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0RC_0LA1LE_1LA1LF_1LC0LA_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_984_04 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LG_0LF0LE_0RG1LD_1RA1RG_0LD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
