(* RRBA7_3419.v — 5 machine-checked BB(7) RRBA proofs (shard 3419) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3419_00 : ~halts (TM_from_str "1RB0RD_0RC1RG_1RD0LE_1RE0RA_1LC1RF_0LC---_1LG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3419_01 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA0LD_1LE1LF_1RA1LG_0LB---_1LC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3419_02 : ~halts (TM_from_str "1RB0RD_1LC1RA_---0RD_0RC1LE_0LF0RB_1LG1LF_1RD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3419_03 : ~halts (TM_from_str "1RB0RE_0RC1LA_0LD1RA_0LA0LF_1LF1RG_0LG---_0RB1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3419_04 : ~halts (TM_from_str "1RB0RE_1RC1RA_0RD0LD_1LE0LA_1LF0RB_0LG0LB_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
