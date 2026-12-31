(* SBC7_19213.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19213) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19213_00 : ~halts (TM_from_str "1RB0RG_1LC---_0LD0LD_1RE0LA_0RF1LA_1LC1RD_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19213_01 : ~halts (TM_from_str "1RB0RG_1LC---_0LD0LD_1RE0LA_0RF1LA_1LC1RD_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19213_02 : ~halts (TM_from_str "1RB0RG_1LC---_0LD0LD_1RE0LG_0RF0LA_0LB1RD_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19213_03 : ~halts (TM_from_str "1RB0RG_1LC---_0LD1LC_0LE0LB_1LF0RG_0RA1RA_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0RD1RC_0RE0RB_1RF0LG_0LA1LA_1LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19213_04 : ~halts (TM_from_str "1RB0RG_1LC---_0LD1LC_0LE0LB_1LF0RG_0RE1RA_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0RD1RC_0RE0RB_1RF0LG_0LE1LA_1LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19213_05 : ~halts (TM_from_str "1RB0RG_1LC---_0RC0LD_1RE0LG_0RF0LA_0LB1RD_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19213_06 : ~halts (TM_from_str "1RB0RG_1LC---_0RE0LD_1RE0LG_0RF0LA_0LB1RD_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19213_07 : ~halts (TM_from_str "1RB0RG_1LC---_0RE0RD_1RA1LE_1RD0LF_1LD1RC_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19213_08 : ~halts (TM_from_str "1RB0RG_1LC---_0RF0LD_0RE1LF_1LB1RC_1LG0RD_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G F E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19213_09 : ~halts (TM_from_str "1RB0RG_1LC---_0RF0LD_0RE1LF_1LF1RC_1LG0RD_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G F E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19213_10 : ~halts (TM_from_str "1RB0RG_1LC---_0RG0LD_1RE0LE_0RF0LA_0LA1RD_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19213_11 : ~halts (TM_from_str "1RB0RG_1LC---_1LD0RD_1LE0LB_1LF0RA_0RE1LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RD0LD_1RE0RB_1RF0LA_0LE1RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19213_12 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_0RF0RF_1RA1RD_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19213_13 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_1LD1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19213_14 : ~halts (TM_from_str "1RB0RG_1LC---_1LE0RD_1RC1LD_0RD1LF_1LG1LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RE0LD_1LC1RD_0LD1RF_1RG1RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
