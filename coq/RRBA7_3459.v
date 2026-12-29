(* RRBA7_3459.v — 5 machine-checked BB(7) RRBA proofs (shard 3459) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3459_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD1LG_1LA1LF_0RD---_1RG0LB_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3459_01 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RD1LB_1RE---_0RA1RE_0RG0RD_1LB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3459_02 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RG_0LE1LA_1LF1LE_0RD0LD_1RB1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3459_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_---0LD_1LE1LD_1RA0LG_0LA1LC_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3459_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LF_0LA1RE_1RF0RB_1RG0LA_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
