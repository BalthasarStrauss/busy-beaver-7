(* RRBA7_3565.v — 5 machine-checked BB(7) RRBA proofs (shard 3565) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3565_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_---1LD_0RE0LG_0RG0RB_0RE0LC_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3565_01 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1RE0RA_1LF0LE_1RD1RG_0RD1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3565_02 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0LD_1LA0LE_1RG1LF_1LG0LD_0RD1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3565_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_0RA1RF_0LF0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3565_04 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG0LD_0LE---_1LF1RE_1RA1LG_1LF0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
