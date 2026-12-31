(* SBC7_15438.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15438) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15438_00 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LG_1LG0LF_0RE0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RG_1RG0RF_0LE0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15438_01 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LG_1LG1LF_0RD0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RG_1RG1RF_0LD0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_15438_02 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LG_1RD1LF_0LA0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RG_1LD1RF_0RA0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15438_03 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LG_1RD1LF_0RD0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RG_1LD1RF_0LD0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15438_04 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1RA_1LG1LF_0LA0LD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1LA_1RG1RF_0RA0RD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15438_05 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1RD_1LG0LF_0RE0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1LD_1RG0RF_0LE0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15438_06 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1RD_1LG0LF_0RE0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1LD_1RG0RF_0LE0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15438_07 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1RD_1LG0LF_0RE0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1LD_1RG0RF_0LE0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15438_08 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1RD_1LG0LF_0RE0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1LD_1RG0RF_0LE0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15438_09 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1RD_1LG0LF_0RE0LF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1LD_1RG0RF_0LE0RF_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15438_10 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1RD_1LG0LF_0RE1RD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1LD_1RG0RF_0LE1LD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15438_11 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0RE0LB_0LC1LF_0LA0LC_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0LE0RB_0RC1RF_0RA0RC_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15438_12 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0RE0LB_0LC1LF_0LA0LD_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0LE0RB_0RC1RF_0RA0RD_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15438_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0RE0LB_0LC1LF_0LA1LE_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0LE0RB_0RC1RF_0RA1RE_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15438_14 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0RE0LE_0LA1LF_0LA---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0LE0RE_0RA1RF_0RA---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
