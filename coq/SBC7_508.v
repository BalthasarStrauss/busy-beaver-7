(* SBC7_508.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 508) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_508_00 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0LE_1LE0LE_1RB0LF_1RC0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD0RE_1RE0RE_1LB0RF_1LC0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_508_01 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0LE_1LE1LB_1RB0LF_1RC0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD0RE_1RE1RB_1LB0RF_1LC0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_508_02 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0RF_1LE1LA_1LB0LD_1LD0RG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD0LF_1RE1RA_1RB0RD_1RD0LG_1RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_508_03 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0RF_1LE1LA_1LB0LD_1LD1RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD0LF_1RE1RA_1RB0RD_1RD1LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_508_04 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0RF_1RE1LA_0LB0LG_1LG0RG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD0LF_1LE1RA_0RB0RG_1RG0LG_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_508_05 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1LA_1RE0LE_0LF0RA_1LD1RG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111010 d1=011010 d1a=01 *)
Lemma sbc7_508_06 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RB_1LD0RE_0LG0LA_1LE0LE_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD1LB_1RD0LE_0RG0RA_1RE0RE_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_508_07 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RB_1RE0RG_1LB1LG_1LG0LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD1LB_1LE0LG_1RB1RG_1RG0RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_508_08 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RC_1LE1LF_1LB0LB_0LG0LE_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD1LC_1RE1RF_1RB0RB_0RG0RE_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_508_09 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RC_1LE1LF_1LB0LB_1LG0LE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD1LC_1RE1RF_1RB0RB_1RG0RE_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_508_10 : ~halts (TM_from_str "1RB---_0RC1LF_1LB1LD_1LE1LA_0RD0LC_1LC1RG_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RB1RD_1RE1RA_0LD0RC_1RC1LG_0LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_508_11 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LG_0LE0LC_1LA0RA_0RG1RF_1LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RG_0RE0RC_1RA0LA_0LG1LF_1RG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_508_12 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RD_0LE0RA_1RB1LF_0LG0RC_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LD_0RE0LA_1LB1RF_0RG0LC_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_508_13 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RD_0LE0RA_1RB1LF_0LG1RF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LD_0RE0LA_1LB1RF_0RG1LF_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_508_14 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RD_0LE0RA_1RB1LF_0LG1RG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LD_0RE0LA_1LB1RF_0RG1LG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
