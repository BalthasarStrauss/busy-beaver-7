(* SBC7_19518.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19518) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19518_00 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD0RE_1RE0LA_0RF---_1LC1RG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19518_01 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD0RE_1RE0LA_0RF---_1LC1RG_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19518_02 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD0RC_1RE0LG_0RG0RF_---1RE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD0LC_1LE0RG_0LG0LF_---1LE_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19518_03 : ~halts (TM_from_str "1RB1LC_1LB1LC_1LD0LF_0RE0LG_0RB1RE_1LE0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RC_1RD0RF_0LE0RG_0LB1LE_1RE0RA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19518_04 : ~halts (TM_from_str "1RB1LC_1LB1LC_1LD0LF_0RE1LG_0RB1RE_1LE0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RC_1RD0RF_0LE1RG_0LB1LE_1RE0RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19518_05 : ~halts (TM_from_str "1RB1LC_1LB1LC_1LD0LG_1RD1LE_---0RF_0RB1RF_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RC_1RD0RG_1LD1RE_---0LF_0LB1LF_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19518_06 : ~halts (TM_from_str "1RB1LC_1LC---_0LB1LD_1RE1RA_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19518_07 : ~halts (TM_from_str "1RB1LC_1LC---_0LD0RA_1RE0LA_0RF0LG_1RC1RD_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19518_08 : ~halts (TM_from_str "1RB1LC_1LC---_0LD0RA_1RE0LA_0RF1LG_1RC1RD_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19518_09 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0LD_0RE0LC_1RF1LG_0RG1RA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_0RE0RD_0LE0RC_1LF1RG_0LG1LA_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19518_10 : ~halts (TM_from_str "1RB1LC_1LC---_0LF0LD_0LE1LB_0RF0LB_1RF1LG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_0RF0RD_0RE1RB_0LF0RB_1LF1RG_1LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C D [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_19518_11 : ~halts (TM_from_str "1RB1LC_1LC---_1LE0LD_0RC1LF_1RC0LB_1RG0RE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1RE0RD_0LC1RF_1LC0RB_1LG0LE_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_19518_12 : ~halts (TM_from_str "1RB1LC_1LC---_1LG0LD_1RE1LF_1RA0RF_1RE0RG_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1RG0RD_1LE1RF_1LA0LF_1LE0LG_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19518_13 : ~halts (TM_from_str "1RB1LC_1LC---_1RA0LD_1LE1RG_1RF1LC_1RD0RF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19518_14 : ~halts (TM_from_str "1RB1LC_1LC---_1RF0LD_1LE0LA_1LB0RF_0RG1RC_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1LF0RD_1RE0RA_1RB0LF_0LG1LC_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
