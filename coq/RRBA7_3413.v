(* RRBA7_3413.v — 5 machine-checked BB(7) RRBA proofs (shard 3413) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3413_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_1LE---_0LF1LG_1LA0RA_0LC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3413_01 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LB_0RA1LB_1LB1RF_0RG0RA_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3413_02 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_1LE0LD_1RA0RC_1RG0RA_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3413_03 : ~halts (TM_from_str "1RB1RF_0LC1RF_---1LD_0LE0LE_0RA1LG_0RA0LF_1LC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3413_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LD_1RF---_1RG0RD_0RD1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
