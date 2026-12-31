(* SBC7_19176.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19176) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19176_00 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_1LC1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19176_01 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1RD_0LA1RF_1RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19176_02 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1RD_0LC1RF_1RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19176_03 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0LE0RA_0RF0LB_1LB0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LE1RD_0RE0LA_0LF0RB_1RB0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19176_04 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_1RE1LF_1LD0RC_1LG1LA_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LE1RD_1LE1RF_1RD0LC_1RG1RA_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19176_05 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_0RE0LD_1LB1RC_0RE1LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19176_06 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_0RE0LD_1LB1RC_0RE1LG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19176_07 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_0RE0LF_1LB1RC_0RE1LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19176_08 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_0RE0LF_1LB1RC_0RE1LG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19176_09 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_0RE0LG_1LB1RC_0RE1LA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19176_10 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_0RE0RG_1LB1RC_0RE1LA_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19176_11 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_1RE0LA_0RF1LC_1LG0RA_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19176_12 : ~halts (TM_from_str "1RB0RG_0LC0LA_---0LD_0LE0RB_1RF1LG_0RG1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RA_---0RD_0RE0LB_1LF1RG_0LG1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19176_13 : ~halts (TM_from_str "1RB0RG_0LC0LA_0LE0RD_1LC0RA_1RF0LF_1RB1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19176_14 : ~halts (TM_from_str "1RB0RG_0LC0LC_0LD1LC_1RE1RA_0RF---_0LB1LG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
