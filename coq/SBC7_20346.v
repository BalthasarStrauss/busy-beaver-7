(* SBC7_20346.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20346) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20346_00 : ~halts (TM_from_str "1RB1RG_0LC---_1LD0RB_1LE0LE_0LF0RA_1RD0LC_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RD0LB_1RE0RE_0RF0LA_1LD0RC_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20346_01 : ~halts (TM_from_str "1RB1RG_0LC---_1LD0RB_1RE1LF_1RA0RE_1RD0LA_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20346_02 : ~halts (TM_from_str "1RB1RG_0LC---_1LD1LD_1LE0LE_0LF0RA_1RD0LC_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RD1RD_1RE0RE_0RF0LA_1LD0RC_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20346_03 : ~halts (TM_from_str "1RB1RG_0LC---_1LD1RC_1RE0LC_1LD1RF_1RG0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20346_04 : ~halts (TM_from_str "1RB1RG_0LC---_1LE1RD_1LE1RF_1RD0LC_1RG0RA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20346_05 : ~halts (TM_from_str "1RB1RG_0LC---_1LF1LD_0RE0LB_0LF1LC_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20346_06 : ~halts (TM_from_str "1RB1RG_0LC---_1RD0LD_0RE0LF_1LB1RC_0RE1LA_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20346_07 : ~halts (TM_from_str "1RB1RG_0LC---_1RD1LC_1LF0LE_0LC1LD_1LB0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LD1RC_1RF0RE_0RC1RD_1RB0LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20346_08 : ~halts (TM_from_str "1RB1RG_0LC---_1RD1LD_1LE0LE_0LF0RA_0RB0LA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LD1RD_1RE0RE_0RF0LA_0LB0RA_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20346_09 : ~halts (TM_from_str "1RB1RG_0LC---_1RE0LD_1LC0RB_1LC1RF_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20346_10 : ~halts (TM_from_str "1RB1RG_0LC---_1RE0LD_1LC1RD_0RA1RF_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20346_11 : ~halts (TM_from_str "1RB1RG_0LC---_1RE0LD_1LC1RD_1LC1RF_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20346_12 : ~halts (TM_from_str "1RB1RG_0LC---_1RE0LD_1LC1RD_1LE1RF_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20346_13 : ~halts (TM_from_str "1RB1RG_0LC---_1RE0LD_1LC1RD_1RB1RF_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20346_14 : ~halts (TM_from_str "1RB1RG_0LC---_1RE0LD_1LC1RE_1LC1RF_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
