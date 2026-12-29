(* SBC7_5998.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5998) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5998_00 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LA1RA_1LG1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RA1LA_1RG1RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5998_01 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LA1RA_1LG1LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RA1LA_1RG1RA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5998_02 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LA1RA_1RF0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RA1LA_1LF0RG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5998_03 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LA1RA_1RF1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RA1LA_1LF1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_5998_04 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LE1LF_1RF0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RE1RF_1LF0RG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5998_05 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LE1RA_0LG1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RE1LA_0RG1RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5998_06 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LE1RA_0RC0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RE1LA_0LC0RG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5998_07 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LE1RA_0RC1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RE1LA_0LC1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_5998_08 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LE1RA_0RE0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RE1LA_0LE0RG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5998_09 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LE1RA_0RE1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RE1LA_0LE1RG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5998_10 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LE1RA_0RE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RE1LA_0LE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5998_11 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LE1RA_0RG0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RE1LA_0LG0RG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5998_12 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LE1RA_1LD0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RE1LA_1RD0RG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5998_13 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LE1RA_1LD1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RE1LA_1RD1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5998_14 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_0LE1RA_1LG1LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_0RE1LA_1RG1RA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
