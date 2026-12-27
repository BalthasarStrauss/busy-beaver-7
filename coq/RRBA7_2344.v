(* RRBA7_2344.v — 5 machine-checked BB(7) RRBA proofs (shard 2344) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2344_00 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LB1LD_1LE---_0RA0LF_1LE0RA_0LC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2344_01 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD0LC_0RE---_1LF1RA_0LA1LF_0RE1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2344_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LF1RE_1LC0RA_0LE0LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2344_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1LE1LE_1LA0LG_1RA0RC_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2344_04 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RF1RD_0LA0RG_1LB1RC_1RB0RC_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
