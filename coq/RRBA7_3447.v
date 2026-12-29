(* RRBA7_3447.v — 5 machine-checked BB(7) RRBA proofs (shard 3447) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3447_00 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD1LG_1LF1LE_0RE0LD_0RA0LC_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3447_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1RD_0RG1LE_0RA0LC_0LE0LG_0LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3447_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1LA1LG_0RA1LF_0LA1RB_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3447_03 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD0LE_1RE0RA_1LC1RF_1LF1RA_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3447_04 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD1RD_1LB0RD_0LE1LA_1LG1LF_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
