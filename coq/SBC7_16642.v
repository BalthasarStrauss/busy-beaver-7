(* SBC7_16642.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16642) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=101000 d1a=101 *)
Lemma sbc7_16642_00 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RG1LD_0LE---_0LF0LB_1RG0RA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;1;0;0;0] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16642_01 : ~halts (TM_from_str "1RB1RB_1LC0RG_---0LD_0LE1RB_1RF1LC_1RA0RA_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16642_02 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LA0LD_0LE---_0RF0LB_1LE1LA_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RA0RD_0RE---_0LF0RB_1RE1RA_1LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16642_03 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LE0LD_1LB0LG_1RF0LA_0RB---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RE0RD_1RB0RG_1LF0RA_0LB---_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16642_04 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LE1RD_---0RC_0LF0RB_1RG0RB_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16642_05 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LE1RD_---0RC_0LF0RB_1RG1RC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16642_06 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LE1RD_---0RC_0LF1RE_1RG0RB_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16642_07 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD0LC_1RE0LA_---0RF_1RA0RE_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16642_08 : ~halts (TM_from_str "1RB1RB_1LC0RG_1RE0LD_0LC1RB_1RF0RA_1RB---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16642_09 : ~halts (TM_from_str "1RB1RB_1LC0RG_1RG0LD_1LE1RB_0RF---_1RA0LB_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16642_10 : ~halts (TM_from_str "1RB1RB_1LC1LD_0LD0LB_0LE0RD_1RA0LF_0LB1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RD_0RD0RB_0RE0LD_1LA0RF_0RB1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16642_11 : ~halts (TM_from_str "1RB1RB_1LC1LF_0LD0LB_1LE---_1RA0LG_0LE0RF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RF_0RD0RB_1RE---_1LA0RG_0RE0LF_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16642_12 : ~halts (TM_from_str "1RB1RB_1LC1LF_0LD0LB_1LE---_1RA0LG_0LE0RF_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RF_0RD0RB_1RE---_1LA0RG_0RE0LF_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16642_13 : ~halts (TM_from_str "1RB1RB_1LC1LF_0LD0LB_1LE---_1RA0LG_0LE0RF_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RF_0RD0RB_1RE---_1LA0RG_0RE0LF_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16642_14 : ~halts (TM_from_str "1RB1RB_1LC1LF_0RA0LD_1LE---_1RB0LG_0LG1RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RF_0LA0RD_1RE---_1LB0RG_0RG1LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
