(* SBC7_1203.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1203) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1203_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LA---_0RF0RA_1LC1LA_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RA---_0LF0LA_1RC1RA_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1203_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LA---_0RF0RA_1LC1LA_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RA---_0LF0LA_1RC1RA_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1203_02 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LA---_1RF0RA_1LC0RE_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RA---_1LF0LA_1RC0LE_1RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1203_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LA---_1RF0RA_1LC0RE_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RA---_1LF0LA_1RC0LE_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1203_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LA---_1RF0RE_1LC0RE_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RA---_1LF0LE_1RC0LE_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1203_05 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LA---_1RF1LG_1LC0RE_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RA---_1LF1RG_1RC0LE_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1203_06 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LA---_1RF1RC_1LC0RE_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RA---_1LF1LC_1RC0LE_1RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1203_07 : ~halts (TM_from_str "1RB0LB_0LC0RF_---1LD_0LE0LA_1LA0RG_1RE0LF_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_---1RD_0RE0RA_1RA0LG_1LE0RF_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1203_08 : ~halts (TM_from_str "1RB0LB_0LC0RF_---1LD_0LE0LA_1LA0RG_1RE0LF_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_---1RD_0RE0RA_1RA0LG_1LE0RF_1RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1203_09 : ~halts (TM_from_str "1RB0LB_0LC0RF_---1LD_0LE0LA_1LA1RG_1RE0LF_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_---1RD_0RE0RA_1RA1LG_1LE0RF_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1203_10 : ~halts (TM_from_str "1RB0LB_0LC0RF_---1LD_0LE0LA_1LA1RG_1RE0LF_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_---1RD_0RE0RA_1RA1LG_1LE0RF_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1203_11 : ~halts (TM_from_str "1RB0LB_0LC0RF_---1LD_0LE0LA_1LF0RF_1RG1RB_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_---1RD_0RE0RA_1RF0LF_1LG1LB_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1203_12 : ~halts (TM_from_str "1RB0LB_0LC0RF_---1LD_0LE0LA_1LF0RG_1LA1RE_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_---1RD_0RE0RA_1RF0LG_1RA1LE_1LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1203_13 : ~halts (TM_from_str "1RB0LB_0LC0RF_---1LD_1LE0LA_1LF0RG_1RG1RB_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_---1RD_1RE0RA_1RF0LG_1LG1LB_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_1203_14 : ~halts (TM_from_str "1RB0LB_0LC0RF_0LA1RD_1RE1LA_0RF1RG_1LC---_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.
