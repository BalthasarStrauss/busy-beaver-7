(* SBC7_19375.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19375) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19375_00 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RF1RD_1RG0LE_0RC0RF_1LB1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19375_01 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RF0LD_0RD1RE_1LB0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LF0RD_0LD1LE_1RB0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19375_02 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RF0RD_0LC1RE_1LB0LC_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LF0LD_0RC1LE_1RB0RC_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19375_03 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RF0RD_0LC1RE_1LF0LC_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LF0LD_0RC1LE_1RF0RC_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19375_04 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RF0RD_0LE0RE_1LB1LA_1RD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LF0LD_0RE0LE_1RB1RA_1LD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19375_05 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RF0RD_0RA0RE_1LD0LC_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LF0LD_0LA0LE_1RD0RC_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19375_06 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RF0RD_0RA0RE_1LD1LA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LF0LD_0LA0LE_1RD1RA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19375_07 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RF0RD_1LA1RE_1LF0LC_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LF0LD_1RA1LE_1RF0RC_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19375_08 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RG0RD_0LF0RE_1LD0LC_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LG0LD_0RF0LE_1RD0RC_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F B [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19375_09 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RG0RD_0LF0RE_1LD1LA_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LG0LD_0RF0LE_1RD1RA_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F B [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19375_10 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RG0RD_1LF0RE_1LD0LC_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LG0LD_1RF0LE_1RD0RC_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19375_11 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LG1RD_0RB0LE_0LA0LF_0LG---_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RG1LD_0LB0RE_0RA0RF_0RG---_1LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19375_12 : ~halts (TM_from_str "1RB1LB_1LC0RD_---1RB_1LE1RA_0LF0LE_0LA0LG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LD_---1LB_1RE1LA_0RF0RE_0RA0RG_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19375_13 : ~halts (TM_from_str "1RB1LB_1LC0RD_---1RB_1LE1RA_0LF0LE_0LA0LG_1RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LD_---1LB_1RE1LA_0RF0RE_0RA0RG_1LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=10001 d1=10101 d1a=101 *)
Lemma sbc7_19375_14 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1RA_---0RE_1RC0LF_1LC0LG_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LD_1RE1LA_---0LE_1LC0RF_1RC0RG_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [0] [1] [1] [1] [1;0;0;0;1] [1;0;1;0;1] [1;1;1;0;0] [1;0;1] [1;1;0;0;1] 15000%N. Qed.
