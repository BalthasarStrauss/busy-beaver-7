(* SBC7_14462.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14462) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14462_00 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0LF_0LF0LE_0RA1LB_1RE1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14462_01 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0RA_0LC0LE_1RA0LF_0LB1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14462_02 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0RB_1LE0LC_0LF1RA_1RA---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14462_03 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0RB_1LE0LC_0LF1RA_1RA---_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14462_04 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0RE_0LF0LE_0RA0LC_1RE1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14462_05 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD1LE_0LE0LC_0LA0RF_---1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD1RE_0RE0RC_0RA0LF_---1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14462_06 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD1LF_0LF0LE_---1LF_0LA0RF_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD1RF_0RF0RE_---1RF_0RA0LF_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14462_07 : ~halts (TM_from_str "1RB0RA_0LB1LC_0RD0LA_1LG0LE_0RF---_1RC1LD_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RB1RC_0LD0RA_1RG0RE_0LF---_1LC1RD_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14462_08 : ~halts (TM_from_str "1RB0RA_0LB1RC_0RD0RG_1LE1RF_0LF1RA_1RB0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14462_09 : ~halts (TM_from_str "1RB0RA_0LB1RC_1RD0RG_0RE0LD_0LF0LD_1LG---_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14462_10 : ~halts (TM_from_str "1RB0RA_0LC---_0LF0RD_0RE1RC_1LC1RF_1RG0LD_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14462_11 : ~halts (TM_from_str "1RB0RA_0LC---_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14462_12 : ~halts (TM_from_str "1RB0RA_0LC---_0RE1RD_0RE1LF_1LF1RG_0LG1RA_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14462_13 : ~halts (TM_from_str "1RB0RA_0LC---_0RF0RD_0LE1RA_1RC0LG_1LD1RE_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14462_14 : ~halts (TM_from_str "1RB0RA_0LC---_0RF0RD_0LE1RA_1RC0LG_1LD1RE_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
