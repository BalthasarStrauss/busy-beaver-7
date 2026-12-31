(* SBC7_17580.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17580) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17580_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_0RF0LB_1LF0RD_0LA1LG_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_0LF0RB_1RF0LD_0RA1RG_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_17580_01 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RG_0LA0RB_1LF1LD_1LC1LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LG_0RA0LB_1RF1RD_1RC1RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17580_02 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RG_1LB1LB_1LD1LF_0LA1LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LG_1RB1RB_1RD1RF_0RA1RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [1] [1] [1;1;0;1] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17580_03 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_1LB0LE_0LD0RF_1LG1RC_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LG_1RB0RE_0RD0LF_1RG1LC_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17580_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LE_1LA0RE_0LB1RF_1LB1RC_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RE_1RA0LE_0RB1LF_1RB1LC_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17580_05 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RE_1LB1LC_1RC1RF_1RC0LC_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LE_1RB1RC_1LC1LF_1LC0RC_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17580_06 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RD_0LG0LE_0LC0LF_1LE0LD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LD_0RG0RE_0RC0RF_1RE0RD_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17580_07 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RC_1LE1RB_1LB1LF_0LE0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LC_1RE1LB_1RB1RF_0RE0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17580_08 : ~halts (TM_from_str "1RB---_1RC0RD_0LB0RE_1LE1RA_0LF1RA_1LB0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0RB0LE_1RE1LA_0RF1LA_1RB0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17580_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LB_1RE0LE_0RG0LF_1LC0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RB_1LE0RE_0LG0RF_1RC0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;1;0;1;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17580_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LF_1LF1LE_0LG0LD_0RF1RB_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RF_1RF1RE_0RG0RD_0LF1LB_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17580_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LF_1RB1LE_0LG0LD_0RF1RB_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RF_1LB1RE_0RG0RD_0LF1LB_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17580_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_0RE1LE_1LG1RB_1LD0RE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_0LE1RE_1RG1LB_1RD0LE_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17580_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_0RC0LE_1LF1LB_0LA0LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_0LC0RE_1RF1RB_0RA0RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17580_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_1RB1LE_1LC0LD_1LA1RB_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_1LB1RE_1RC0RD_1RA1LB_1RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
