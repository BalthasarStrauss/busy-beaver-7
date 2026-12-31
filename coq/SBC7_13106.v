(* SBC7_13106.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13106) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13106_00 : ~halts (TM_from_str "1RB0LA_1LC---_1RA0LD_1RE0RG_0RF1LD_1RC1RD_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13106_01 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RG0LD_1RE0LA_1RB0RF_1RC---_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13106_02 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RG0LD_1RE0LA_1RB---_1RC0RF_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13106_03 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RA0RD_0RE1RD_1LE1LB_1LB0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RF_1LA0LD_0LE1LD_1RE1RB_1RB0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13106_04 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RE_1RF0LG_---0LG_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LE_1LF0RG_---0RG_0RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13106_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LB0LD_1LA0LF_0RB1LA_1RC1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RB0RD_1RA0RF_0LB1RA_1LC1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13106_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC0LD_1LA0LF_0RB0LF_0RD0LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC0RD_1RA0RF_0LB0RF_0LD0RG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13106_07 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC0LD_1LA0LF_0RB0LF_0RD0LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC0RD_1RA0RF_0LB0RF_0LD0RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13106_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC0LD_1LA0LF_0RB1LA_0RD0LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC0RD_1RA0RF_0LB1RA_0LD0RG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13106_09 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC0LD_1LA0LF_0RB1LA_0RD0LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC0RD_1RA0RF_0LB1RA_0LD0RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13106_10 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC0LD_1LA0LF_0RB1LF_0RD1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC0RD_1RA0RF_0LB1RF_0LD1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13106_11 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RE0LD_1RE1RF_0RF1RD_0LA1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13106_12 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LE0RD_1RF0LE_1LA1RE_1RC1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13106_13 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RA0LD_0RE0RB_1LA0RG_1RC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13106_14 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RG0LD_1LE0RA_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LG0RD_1RE0LA_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
