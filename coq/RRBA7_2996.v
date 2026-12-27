(* RRBA7_2996.v — 5 machine-checked BB(7) RRBA proofs (shard 2996) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2996_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1RB0LE_0LF1LA_0RD1LG_0RA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2996_01 : ~halts (TM_from_str "1RB0LC_1LA1LC_0RD1RD_0LE0RF_1LA0LC_1RG---_0RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2996_02 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RC1LD_1RE0LF_---1RA_0LF1LC_1LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2996_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RA0LG_0LF1LA_0RA1LD_0LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2996_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RF_0LC1LA_1LF1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
