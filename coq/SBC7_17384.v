(* SBC7_17384.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17384) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17384_00 : ~halts (TM_from_str "1RB---_0LC0LD_1RG0RD_1RE1LF_1LF0RC_1LB1LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LG0LD_1LE1RF_1RF0LC_1RB1RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_17384_01 : ~halts (TM_from_str "1RB---_0LC0LD_1RG0RD_1RE1LF_1LF0RC_1LB1LA_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LG0LD_1LE1RF_1RF0LC_1RB1RA_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17384_02 : ~halts (TM_from_str "1RB---_0LC0LE_0RD0RD_1RE1LB_1LF1RC_1LG0LF_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0LD0LD_1LE1RB_1RF1LC_1RG0RF_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17384_03 : ~halts (TM_from_str "1RB---_0LC0LE_1LA0RD_1RE1LB_1LF1RG_1LD0LF_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RA0LD_1LE1RB_1RF1LG_1RD0RF_0LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17384_04 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1LD_0LA0RF_1LB1LG_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1RD_0RA0LF_1RB1RG_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17384_05 : ~halts (TM_from_str "1RB---_0LC0RE_0LF0RD_1LA0LB_1LC0RC_1LG1LE_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0RF0LD_1RA0RB_1RC0LC_1RG1RE_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17384_06 : ~halts (TM_from_str "1RB---_0LC0RE_0LF0RD_1LA0LB_1LC0RG_0RA1LE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0RF0LD_1RA0RB_1RC0LG_0LA1RE_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17384_07 : ~halts (TM_from_str "1RB---_0LC0RE_1LB1RD_1LE1LA_0RF0LD_0RG1LA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RB1LD_1RE1RA_0LF0RD_0LG1RA_1RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17384_08 : ~halts (TM_from_str "1RB---_0LC0RG_0LD0RB_0LE0LA_1LF1LB_1RG1RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RD0LB_0RE0RA_1RF1RB_1LG1LF_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17384_09 : ~halts (TM_from_str "1RB---_0LC0RG_1LD0LC_1RE0LG_1LC0RF_1RD0RA_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD0RC_1LE0RG_1RC0LF_1LD0LA_1LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17384_10 : ~halts (TM_from_str "1RB---_0LC1LB_1RE1LD_1RC0RD_1LF0RG_0LB0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RB_1LE1RD_1LC0LD_1RF0LG_0RB0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G B [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17384_11 : ~halts (TM_from_str "1RB---_0LC1LC_0RE0LD_1LB1LF_0RD0LB_1RG1RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_0LE0RD_1RB1RF_0LD0RB_1LG1LA_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17384_12 : ~halts (TM_from_str "1RB---_0LC1LE_0LD0LB_1LE1LF_0RF0RG_1LB1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RD0RB_1RE1RF_0LF0LG_1RB1LG_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17384_13 : ~halts (TM_from_str "1RB---_0LC1LG_0LF1RD_0RE0LG_1LC0RB_0RA1LE_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0RF1LD_0LE0RG_1RC0LB_0LA1RE_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17384_14 : ~halts (TM_from_str "1RB---_0LC1LG_1LE0RD_1RC1LD_0LA1LF_1LG0LB_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1RE0LD_1LC1RD_0RA1RF_1RG0RB_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
