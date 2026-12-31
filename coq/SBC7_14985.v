(* SBC7_14985.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14985) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14985_00 : ~halts (TM_from_str "1RB0RF_0RC---_0RD1LE_1LE1RF_0LF1RA_1RG0LC_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14985_01 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_1LD1LE_1LF1LB_0LG1LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_1RD1RE_1RF1RB_0RG1RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14985_02 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_1LD1LE_1LF1RE_0LG1LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_1RD1RE_1RF1LE_0RG1RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14985_03 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RF_1RE0LD_1LA0RF_1RG0LC_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14985_04 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1LA_0LE1RA_1RC1LF_0LG1RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD1RA_0RE1LA_1LC1RF_0RG1LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14985_05 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1LG_0LE1RF_0RF1LC_0LA0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD1RG_0RE1LF_0LF1RC_0RA0RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14985_06 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1LG_0LE1RF_1RF1LC_0LA0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD1RG_0RE1LF_1LF1RC_0RA0RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14985_07 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RE_0LE0RA_1RG0LF_0RC1RD_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14985_08 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RE_0LE0RG_0RF1LD_0LA0RB_0LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14985_09 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RE_0LE1RF_0RG0RF_0LC0LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14985_10 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RE_0LE1RF_0RG1RC_0LC0LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14985_11 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RF_0LE0LB_0RF1LC_0LA1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LF_0RE0RB_0LF1RC_0RA1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14985_12 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RF_0LE0LB_1RB1LC_0LA1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LF_0RE0RB_1LB1RC_0RA1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14985_13 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RF_0LE0LG_0RF1LC_0LA1LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LF_0RE0RG_0LF1RC_0RA1RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14985_14 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RF_0LE0LG_1RF1LC_0LA1LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LF_0RE0RG_1LF1RC_0RA1RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
