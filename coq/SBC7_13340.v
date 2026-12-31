(* SBC7_13340.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13340) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13340_00 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE1LD_0LB0RC_1RB0RE_0RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13340_01 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE1LD_0LB1LG_1RB0RE_0RA0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13340_02 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RF0LD_1LE---_0RF0LG_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_1LF0RD_1RE---_0LF0RG_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13340_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RF0LD_1LE---_1RB0LG_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_1LF0RD_1RE---_1LB0RG_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13340_04 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RF0LD_1LE---_1RB0LG_0LG1LA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_1LF0RD_1RE---_1LB0RG_0RG1RA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13340_05 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LD1RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13340_06 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LD1RA_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13340_07 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LC0RD_1RA0LE_1LF1RC_1LD0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_0RC0LD_1LA0RE_1RF1LC_1RD0RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13340_08 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RE1LD_0LE1LD_1RE1RF_0RA0RB_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13340_09 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RE1RD_0LE1LD_1RE1RF_0RA0RB_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_13340_10 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1LE_0LA1LC_1RF0RE_0RG1RC_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_0RD1RE_0RA1RC_1LF0LE_0LG1LC_1RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B C [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13340_11 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1RF_0LE1LD_1RB1RF_0RA0RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13340_12 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1RF_0LE1LD_1RB1RF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13340_13 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1RF_0LE1LD_1RE1RF_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13340_14 : ~halts (TM_from_str "1RB0LB_1RC0LB_0LD0RE_0LA0RE_1RF---_1LG0RG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
