(* RRBA7_906.v — 5 machine-checked BB(7) RRBA proofs (shard 906) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_906_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LD0LC_0LE1LC_0RF---_1RG1LA_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_906_01 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RG_0LE0LD_0LF0RD_1LA1LC_0LF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_906_02 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA0RD_0RB1RF_0LF1RC_1LA0RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_906_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RF1LD_0RA1LF_1LF---_1RB0LG_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_906_04 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LG1LD_1LE---_1LA0RB_1RE1LG_0LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
