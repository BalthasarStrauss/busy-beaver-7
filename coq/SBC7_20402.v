(* SBC7_20402.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20402) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20402_00 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LF0RD_---1RE_1RF0RD_0LA0LD_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RF0LD_---1LE_1LF0LD_0RA0RD_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20402_01 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LF0RD_---1RE_1RF0RD_0LA1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RF0LD_---1LE_1LF0LD_0RA1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=8 qL=0 qR=1 d0=010111 d1=110111 d1a=11 *)
Lemma sbc7_20402_02 : ~halts (TM_from_str "1RB1RG_1LC1RA_---1LD_0LE1LB_1LF0LF_1RB0LG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 8%nat E B A [0] [1] [1;1;0] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_20402_03 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LF0LD_1LE0RB_0RD---_1LD0LC_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RF0RD_1RE0LB_0LD---_1RD0RC_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [0] [1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_20402_04 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LF0LD_1LE0RB_0RD---_1LD0LC_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RF0RD_1RE0LB_0LD---_1RD0RC_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [0] [1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20402_05 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_1LC1RB_---1RF_1RB0RD_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_20402_06 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LB_1RE---_1RF0RF_0RA0RE_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [0] [1] [0] [1;0;0;0] [1;0;1;1] [1;1;0;1] [1;0;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20402_07 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD1LD_1LE0LC_1LF0RA_0RE---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD1RD_1RE0RC_1RF0LA_0LE---_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20402_08 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD1LD_1LE0LC_1LF0RA_0RE---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD1RD_1RE0RC_1RF0LA_0LE---_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20402_09 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LE1LD_1LC0LC_1LF0RG_0RE---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RE1RD_1RC0RC_1RF0LG_0LE---_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20402_10 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LE0LD_0LC0RC_1LF0LA_0RA0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RE0RD_0RC0LC_1RF0RA_0LA0LA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20402_11 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LE1LD_1LC0LC_1LF0RG_0RE---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RE1RD_1RC0RC_1RF0LG_0LE---_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20402_12 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LB_---1RE_1RF0RG_0RA0RE_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20402_13 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LB_1RF0RE_0LC1RF_0RA0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20402_14 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LB_1RF1RE_1RF0LF_0RA0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
