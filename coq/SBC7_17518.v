(* SBC7_17518.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17518) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17518_00 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE0LD_1LB0LF_1RG0LB_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1RE0RD_1RB0RF_1LG0RB_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17518_01 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RF_1LE0LD_0LA0LG_1RB1RB_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LF_1RE0RD_0RA0RG_1LB1LB_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17518_02 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LF_1RG0LE_1LC0LF_0RE1LA_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD1RF_1LG0RE_1RC0RF_0LE1RA_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17518_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_0LF1LE_1LD0LD_1LG0RA_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_0RF1RE_1RD0RD_1RG0LA_1LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17518_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_1LF1LE_1LD0LD_1LA0LG_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_1RF1RE_1RD0RD_1RA0RG_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17518_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_1LF1LE_1LD0LD_1LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_1RF1RE_1RD0RD_1RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17518_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_1RB1LE_0LF0LD_0LG1LA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_1LB1RE_0RF0RD_0RG1RA_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17518_07 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0LA1LE_1LG1LF_0LC0RG_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0RA1RE_1RG1RF_0RC0LG_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17518_08 : ~halts (TM_from_str "1RB---_1RC1LD_0LB1RD_0RE0RC_1LF1LA_0LG0LF_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0RB1LD_0LE0LC_1RF1RA_0RG0RF_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17518_09 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RF_1LE0LD_0LA0LF_1LC0LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LF_1RE0RD_0RA0RF_1RC0RG_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17518_10 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RF_1LE0LD_1LB0LF_0LG0RA_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LF_1RE0RD_1RB0RF_0RG0LA_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17518_11 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1LB_0LB0RB_0LG0LC_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1RB_0RB0LB_0RG0RC_0LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17518_12 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1LA_1LE0RE_0LB1RC_0LC0LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD1RA_1RE0LE_0RB1LC_0RC0RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17518_13 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RB_0RB0LE_1LF1LD_1RC0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LB_0LB0RE_1RF1RD_1LC0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17518_14 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RG_0LB1LE_1LB1LA_0LD0RD_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LG_0RB1RE_1RB1RA_0RD0LD_0LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.
