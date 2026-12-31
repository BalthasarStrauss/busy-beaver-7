(* SBC7_17701.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17701) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17701_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_0LF1LE_1LD0LD_1LA0RG_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_0RF1RE_1RD0RD_1RA0LG_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17701_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_1LF1LE_1LD0LD_1LA1LG_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_1RF1RE_1RD0RD_1RA1RG_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17701_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LB_1LA0LE_0RC0LF_0LE1LC_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RB_1RA0RE_0LC0RF_0RE1RC_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F E [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17701_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LE_1LA1LE_1RG0LF_0LB0RC_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RE_1RA1RE_1LG0RF_0RB0LC_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17701_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_0LF1LE_1LD0LD_1LA0RG_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_0RF1RE_1RD0RD_1RA0LG_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110100 d1=001100 d1a=001 *)
Lemma sbc7_17701_05 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LD_1LE0LG_1LF0LE_0LG0LC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RD_1RE0RG_1RF0RE_0RG0RC_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [1;0;1] [0] [1;1;0;1;0;0] [0;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17701_06 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LD_1LE0LG_1LF1LE_1RC0LC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RD_1RE0RG_1RF1RE_1LC0RC_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17701_07 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0RB0LE_1LF1LD_0LD0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0LB0RE_1RF1RD_0RD0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17701_08 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RA_1LE1RD_1LG1LF_0LC0LE_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LA_1RE1LD_1RG1RF_0RC0RE_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17701_09 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RA_0RD0LE_1RB0LF_1LE0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LA_0LD0RE_1LB0RF_1RE0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17701_10 : ~halts (TM_from_str "1RB---_1RC1LD_1LD1RF_0RF0LE_0LF1LD_1LG0RA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RD1LF_0LF0RE_0RF1RD_1RG0LA_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17701_11 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1LA1RC_0LF0LB_1LD0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD0LA_1RA1LC_0RF0RB_1RD0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17701_12 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RF_1LE0LD_0LA0LG_1RB1RB_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LF_1RE0RD_0RA0RG_1LB1LB_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17701_13 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RF_1LE0LD_1LB0LF_1LG0RA_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LF_1RE0RD_1RB0RF_1RG0LA_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17701_14 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RG_1LE0LD_1LF0LG_1RC0RA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LG_1RE0RD_1RF0RG_1LC0LA_0RF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
