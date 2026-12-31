(* SBC7_17581.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17581) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17581_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_1LE1LD_1LB0LF_0LD0RF_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LF_1RE1RD_1RB0RF_0RD0LF_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17581_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LB_0LG0LE_1RA0LF_0LE1LC_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RB_0RG0RE_1LA0RF_0RE1RC_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17581_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LF_0LF0LE_0LA0LC_1RD0RG_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RF_0RF0RE_0RA0RC_1LD0LG_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17581_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_0LF1LE_1LD0LD_1LA0RA_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_0RF1RE_1RD0RD_1RA0LA_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17581_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_1LF1LE_1LD0LD_1LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_1RF1RE_1RD0RD_1RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17581_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_1RB1LE_0LF0LD_1LD1LA_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_1LB1RE_0RF0RD_1RD1RA_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17581_06 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0LA1LE_1LG1LF_0LC0RG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0RA1RE_1RG1RF_0RC0LG_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17581_07 : ~halts (TM_from_str "1RB---_1RC1LD_0LB0LE_1LE0RE_0LG1RF_0RD0RC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0RB0RE_1RE0LE_0RG1LF_0LD0LC_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17581_08 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RG_1LC1LE_1LF0LF_0LA0LD_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LG_1RC1RE_1RF0RF_0RA0RD_1LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17581_09 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RC_0RA1LE_0LF0RG_1LC0LD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB1LC_0LA1RE_0RF0LG_1RC0RD_1RF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [1;1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17581_10 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RA_0RB0LE_1RB0LF_1LE0LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LA_0LB0RE_1LB0RF_1RE0RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17581_11 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LE_1LA1LB_0LF0RB_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD0RE_1RA1RB_0RF0LB_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17581_12 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RD_0LF1LB_0LF0RB_1LG0LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LD_0RF1RB_0RF0LB_1RG0RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17581_13 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RF_1LE0LD_0LA0LF_0LG1RF_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LF_1RE0RD_0RA0RF_0RG1LF_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17581_14 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RG_1LE0LD_1LF0LG_1RC0RA_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LG_1RE0RD_1RF0RG_1LC0LA_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
