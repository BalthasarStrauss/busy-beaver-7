(* SBC7_13150.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13150) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13150_00 : ~halts (TM_from_str "1RB---_1LC0RE_1RG1LD_0RE1RE_0RG0LF_1LC1RD_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13150_01 : ~halts (TM_from_str "1RB---_1LC0RE_1RG1LD_1RE1RB_0RG0LF_1LC0RG_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13150_02 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0LE_0RA1RB_0RG0LD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13150_03 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0LE_0RA1RC_0RG1RA_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13150_04 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1RE1RB_0RA1LB_0RG0LC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13150_05 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1RD_0RE0LC_1RF1LC_0RG0LD_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13150_06 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_1LE0LC_1RF1RC_1RG0RA_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13150_07 : ~halts (TM_from_str "1RB---_1LC0RF_0RA1LD_0LE0LA_1RF0LG_1LG0RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LA1RD_0RE0RA_1LF0RG_1RG0LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_13150_08 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_0LE0LB_1RE1RB_1RG0LB_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13150_09 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE0LG_0LB0LD_1RB1LF_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE0RG_0RB0RD_1LB1RF_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13150_10 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LE_0LB0LG_1RB1LF_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RE_0RB0RG_1LB1RF_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13150_11 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LG_0LB0LD_1RB1LA_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RG_0RB0RD_1LB1RA_0LG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13150_12 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LG_0RF0LD_1RB1LA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RG_0LF0RD_1LB1RA_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13150_13 : ~halts (TM_from_str "1RB---_1LC0RF_1LB0LD_1LE0LG_0RF0LA_0RB1LA_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RB0RD_1RE0RG_0LF0RA_0LB1RA_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13150_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LC0LD_1LE0LG_0RF0LA_0RB1LA_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RC0RD_1RE0RG_0LF0RA_0LB1RA_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
