(* SBC7_20125.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20125) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20125_00 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_0LA1LD_0RA0RF_0LD0RG_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20125_01 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_0LA1LD_0RA0RF_0LD0RG_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20125_02 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_0LA1LD_0RG0RF_0LC0RC_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20125_03 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_0LA1LD_0RG0RF_0LC0RC_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20125_04 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_0LA1LD_0RG0RF_0LD0RC_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20125_05 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_0LA1LD_0RG0RF_0LD0RC_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20125_06 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_0LA1LD_0RG0RF_0LD0RC_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20125_07 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RF_0RB1LE_0LA1LE_0RA0RG_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_20125_08 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0LD_1RE0RA_0LF0RG_1RA1LG_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20125_09 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RA_1LE1LB_1LF0LG_0RA1LD_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_0LD0LA_1RE1RB_1RF0RG_0LA1RD_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20125_10 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RA_1LE1LB_1LF0LG_0RA1LD_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_0LD0LA_1RE1RB_1RF0RG_0LA1RD_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20125_11 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RA_1LE1LB_1LF0LG_0RA1LD_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_0LD0LA_1RE1RB_1RF0RG_0LA1RD_0RF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20125_12 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RA_1LE1LB_1LF0LG_1RA1LD_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_0LD0LA_1RE1RB_1RF0RG_1LA1RD_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20125_13 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RF_0LE0LC_0LF0RG_1RA0RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20125_14 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RF_0LE0LD_0LF0RG_1RA0RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
