(* SBC7_14199.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14199) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14199_00 : ~halts (TM_from_str "1RB0LF_1LC---_0LA0LD_1RE1RB_1RF0RB_0LE0RG_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14199_01 : ~halts (TM_from_str "1RB0LF_1LC---_0LD0RD_1RA1RE_1LE0RF_0RG1LG_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14199_02 : ~halts (TM_from_str "1RB0LF_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_14199_03 : ~halts (TM_from_str "1RB0LF_1LC---_0LG0LD_1RE1LF_1RA1RG_1LC0RD_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0RG0RD_1LE1RF_1LA1LG_1RC0LD_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_14199_04 : ~halts (TM_from_str "1RB0LF_1LC---_0LG0LD_1RE1LG_1RA1RG_1RC0RD_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0RG0RD_1LE1RG_1LA1LG_1LC0LD_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14199_05 : ~halts (TM_from_str "1RB0LF_1LC---_0RD0LC_1LE1RG_1LF0RC_1RA1RC_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14199_06 : ~halts (TM_from_str "1RB0LF_1LC---_0RD0LC_1LE1RG_1LF0RC_1RA1RC_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14199_07 : ~halts (TM_from_str "1RB0LF_1LC---_0RE0LD_1RC1LE_0LA0RF_0LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0LE0RD_1LC1RE_0RA0LF_0RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14199_08 : ~halts (TM_from_str "1RB0LF_1LC---_0RE1RD_0LA0RC_1LE1LD_0LG0LB_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0LE1LD_0RA0LC_1RE1RD_0RG0RB_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14199_09 : ~halts (TM_from_str "1RB0LF_1LC---_0RE1RD_0LA0RC_1LE1LD_1LG0LB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0LE1LD_0RA0LC_1RE1RD_1RG0RB_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14199_10 : ~halts (TM_from_str "1RB0LF_1LC---_0RG1RD_1LE0LC_1RA0LD_1RE1RC_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14199_11 : ~halts (TM_from_str "1RB0LF_1LC---_1LD0LD_1RE0RF_1LD1RG_0LB1LC_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14199_12 : ~halts (TM_from_str "1RB0LF_1LC---_1LD0LD_1RE0RF_1LD1RG_1LG1LC_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14199_13 : ~halts (TM_from_str "1RB0LF_1LC---_1LD1LC_0RE0LF_0RA0RF_1RE0LG_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1RD1RC_0LE0RF_0LA0LF_1LE0RG_1RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14199_14 : ~halts (TM_from_str "1RB0LF_1LC---_1LD1LC_1RE0LF_0RA0RD_1RE0LG_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1RD1RC_1LE0RF_0LA0LD_1LE0RG_1RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
