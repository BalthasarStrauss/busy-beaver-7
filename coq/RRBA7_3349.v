(* RRBA7_3349.v — 5 machine-checked BB(7) RRBA proofs (shard 3349) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3349_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LC_0RE1RG_0LB1RF_0RB1RE_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3349_01 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RA_1LE1LD_0RB0LC_1LA1LG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3349_02 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD0RA_0LE1LG_0RA1LF_0LB0RB_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3349_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1LA---_0RA1LF_0LG1LG_0LE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3349_04 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_1LA0LD_1RF1RE_1LD0RG_1LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
