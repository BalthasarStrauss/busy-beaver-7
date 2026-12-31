(* SBC7_17761.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17761) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17761_00 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0RD_1LE1RB_0LF0LE_0LB0LG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_0LD0LD_1RE1LB_0RF0RE_0RB0RG_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17761_01 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0LG_1RE0LE_0RD1LF_1LD0LA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_1RD0RG_1LE0RE_0LD1RF_1RD0RA_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17761_02 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1LF_0LF1LE_1RE0LB_1LG0RG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB1RF_0RF1RE_1LE0RB_1RG0LG_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17761_03 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LE_1LA1LF_0LF0RB_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD0RE_1RA1RF_0RF0LB_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17761_04 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RG_1LD0LB_1LF1RC_1LB1LA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD0LG_1RD0RB_1RF1LC_1RB1RA_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17761_05 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1RC_1LD1LE_0LG0LF_1LB0LD_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD1LC_1RD1RE_0RG0RF_1RB0RD_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17761_06 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1RG_1LB1RD_0RG0LF_0LG1LE_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1LD1LG_1RB1LD_0LG0RF_0RG1RE_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17761_07 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RG_0LB1LA_0LC0RD_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LG_0RB1RA_0RC0LD_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17761_08 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RG_0LB1LA_1LG0LC_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LG_0RB1RA_1RG0RC_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B G [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17761_09 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1LB_0LB0RB_0LG0LC_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1RB_0RB0LB_0RG0RC_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17761_10 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_1LE0RE_0LB1RC_1LE0LC_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RG_1RE0LE_0RB1LC_1RE0RC_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17761_11 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RE_1LB0LD_1LC0RB_0LG0LC_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LE_1RB0RD_1RC0LB_0RG0RC_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17761_12 : ~halts (TM_from_str "1RB---_1RC1LG_0LD0RA_0LG0RE_1LF0LD_1RB0LE_0RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_0RD0LA_0RG0LE_1RF0RD_1LB0RE_0LG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17761_13 : ~halts (TM_from_str "1RB---_1RC1LG_0LD0RA_0LG0RE_1LF0LD_1RB0LE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_0RD0LA_0RG0LE_1RF0RD_1LB0RE_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17761_14 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_0LF1LE_1LD0LD_1LG0RA_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_0RF1RE_1RD0RD_1RG0LA_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
