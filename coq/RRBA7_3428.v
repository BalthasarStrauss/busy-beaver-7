(* RRBA7_3428.v — 5 machine-checked BB(7) RRBA proofs (shard 3428) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3428_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RA_1LE0LD_0LF0RB_1LG1LA_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3428_01 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LE0LD_1LB---_0LF1LF_1RG0RF_0RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3428_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_1RE0RA_1LC0LC_0RA1RE_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3428_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_0RD0RB_1LD0LE_0LA1LB_1RG1RD_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3428_04 : ~halts (TM_from_str "1RB0RC_1RC0RB_1LD0RB_1LA0LE_1LF0RD_0LC0LG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
