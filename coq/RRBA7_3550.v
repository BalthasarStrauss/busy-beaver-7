(* RRBA7_3550.v — 5 machine-checked BB(7) RRBA proofs (shard 3550) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3550_00 : ~halts (TM_from_str "1RB1LG_1RC0RD_0LD1RA_0RG0RE_1LF---_0RA0LD_0LF0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3550_01 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RG_1RF1RC_1LB---_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3550_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RG_0RE---_0LF0LF_1LA1LE_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3550_03 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_0RE0RG_0LB1RF_0RD0LA_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3550_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LA1RD_1LA0LC_1LD1LG_1RB1RF_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
