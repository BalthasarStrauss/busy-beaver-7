(* RRBA7_3358.v — 5 machine-checked BB(7) RRBA proofs (shard 3358) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3358_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1RB0LE_0LF1LA_0RA1LG_0RA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3358_01 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD1RE_0LB0RF_0LA1RD_1RG---_0RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3358_02 : ~halts (TM_from_str "1RB0LD_0LC1RB_1LD0RC_0LE1LG_0RA1LF_0LA0RD_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3358_03 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA0RD_0RB1RC_1LC0RF_0RG0LC_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3358_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1LE1LE_1LA0LD_0RE0RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
