(* RRBA7_850.v — 5 machine-checked BB(7) RRBA proofs (shard 850) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_850_00 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LG1RD_1LF1LE_0LB0RC_0LA1RE_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_850_01 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LG_1LA1RF_0LD1LF_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_850_02 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LF0LD_1RE1LB_0RC0LB_1RG0LG_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_850_03 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_1RG---_1LD1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_850_04 : ~halts (TM_from_str "1RB0RB_0RC0RF_1RD1LD_1LE1RA_---1LA_0LF1LG_0LB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
