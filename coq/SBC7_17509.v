(* SBC7_17509.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17509) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17509_00 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RF_1LB1RB_0LB1LG_0LE1LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LF_1RB1LB_0RB1RG_0RE1RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17509_01 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RD_1LB1RB_0LB1LF_0LG0LA_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LD_1RB1LB_0RB1RF_0RG0RA_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17509_02 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RD_1LB1RB_0LB1LF_0LG0LA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LD_1RB1LB_0RB1RF_0RG0RA_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17509_03 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LB_0RD1RE_1LB1RB_0LB1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RB_0LD1LE_1RB1LB_0RB1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17509_04 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LE_0LE0RF_0RA1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RE_0RE0LF_0LA1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17509_05 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LE_0LE1RB_0RA1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RE_0RE1LB_0LA1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17509_06 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RF_0LE1RG_1LB1LC_0LA1RB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LF_0RE1LG_1RB1RC_0RA1LB_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17509_07 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RF_0LE1RG_1LB1LC_0LA1RB_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LF_0RE1LG_1RB1RC_0RA1LB_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17509_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_0RB0RG_0LG0LC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_0LB0LG_0RG0RC_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17509_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LG_0LE0LA_1RB1LF_0LG1LD_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0RG_0RE0RA_1LB1RF_0RG1RD_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17509_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0LE_0LA1LF_1LG0LD_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0RE_0RA1RF_1RG0RD_0LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17509_11 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RD_0LE1RB_1LF1LC_0RD0LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LD_0RE1LB_1RF1RC_0LD0RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17509_12 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RD_0LE1RB_1LF1LC_0RD0LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LD_0RE1LB_1RF1RC_0LD0RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17509_13 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LG_0LE1RB_0RA1LF_0LG0LA_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RG_0RE1LB_0LA1RF_0RG0RA_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17509_14 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RA_1LE1RD_1LG1LF_1RB0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LA_1RE1LD_1RG1RF_1LB0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
