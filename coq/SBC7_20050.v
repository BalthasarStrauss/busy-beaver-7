(* SBC7_20050.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20050) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20050_00 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC0RG_1LF0LA_0RA0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC0LG_1RF0RA_0LA0LD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20050_01 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC0RG_1LF0LE_0RA0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC0LG_1RF0RE_0LA0LD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20050_02 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC1RG_1LF0LA_0RA0RD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC1LG_1RF0RA_0LA0LD_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20050_03 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC1RG_1LF0LE_0RA0RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC1LG_1RF0RE_0LA0LD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20050_04 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC1RG_1LF0LE_0RA0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC1LG_1RF0RE_0LA0LD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20050_05 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC1RG_1LF0LE_0RA0RD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC1LG_1RF0RE_0LA0LD_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20050_06 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0RD_---0RB_1RB1LG_1RA1RC_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20050_07 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC---_1LF0LA_0RA0RG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC---_1RF0RA_0LA0LG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20050_08 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC---_1LF0LA_0RA0RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC---_1RF0RA_0LA0LG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20050_09 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC---_1LF0LA_0RA0RG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC---_1RF0RA_0LA0LG_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20050_10 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC---_1LF0LA_0RA0RG_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC---_1RF0RA_0LA0LG_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20050_11 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC---_1LF0LA_0RA0RG_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC---_1RF0RA_0LA0LG_0LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20050_12 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC---_1LF0LA_0RA0RG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC---_1RF0RA_0LA0LG_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20050_13 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC---_1LF0LA_0RA0RG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC---_1RF0RA_0LA0LG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20050_14 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC0LG_1LA0LA_0RA1RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC0RG_1RA0RA_0LA1LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.
