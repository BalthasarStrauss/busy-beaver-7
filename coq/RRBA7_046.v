(* RRBA7_046.v — 5 machine-checked BB(7) RRBA proofs (shard 46) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_046_00 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LE1LD_1LE0RD_1RE0LF_1LG1RA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_046_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1RD_0RA1LE_0LA1LF_1LA0RG_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_046_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_1LE1LD_0RD1LA_1RD0LF_0LE0LG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_046_03 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_1RE---_0RA0RF_0RG---_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_046_04 : ~halts (TM_from_str "1RB0LC_1LC0RE_---1LD_1LA1LE_1RB0LF_1RA0LG_0RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
