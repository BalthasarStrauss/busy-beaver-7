(* RRBA7_356.v — 5 machine-checked BB(7) RRBA proofs (shard 356) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_356_00 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LF1LD_1RE1LG_1LF0RE_1LA---_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_356_01 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LE1LA_1RE1RA_1LA0RF_0RB1RG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_356_02 : ~halts (TM_from_str "1RB0RE_0LC1LB_0LD1LD_0LE1LA_1LF1RA_1LG---_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_356_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA0RG_1RF0RB_1RA---_1LF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_356_04 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA1LD_0RB1LF_0RE1RA_1LG0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
