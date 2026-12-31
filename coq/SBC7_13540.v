(* SBC7_13540.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13540) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13540_00 : ~halts (TM_from_str "1RB0LC_1LC1LG_0LE1RD_0LB0LA_1RF1LB_0RB0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0RE1LD_0RB0RA_1LF1RB_0LB0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13540_01 : ~halts (TM_from_str "1RB0LC_1LC1LG_0LE1RD_0LB1LA_0LF---_1RA0LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0RE1LD_0RB1RA_0RF---_1LA0RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13540_02 : ~halts (TM_from_str "1RB0LC_1LC1LG_0LF0RD_---1LE_0LF0RE_1RA1LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0RF0LD_---1RE_0RF0LE_1LA1RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13540_03 : ~halts (TM_from_str "1RB0LC_1LC1LG_0LF0RD_0LA0LE_0RB---_1RA1LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0RF0LD_0RA0RE_0LB---_1LA1RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13540_04 : ~halts (TM_from_str "1RB0LC_1LC1LG_0LF0RD_0LA1LE_0LF---_1RA1LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0RF0LD_0RA1RE_0RF---_1LA1RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13540_05 : ~halts (TM_from_str "1RB0LC_1LC1LG_0RA0LD_1LE---_1RF0LF_0LC0RB_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0LA0RD_1RE---_1LF0RF_0RC0LB_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13540_06 : ~halts (TM_from_str "1RB0LC_1LC1LG_0RA0LD_1LE---_1RF0LF_0LC0RB_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0LA0RD_1RE---_1LF0RF_0RC0LB_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13540_07 : ~halts (TM_from_str "1RB0LC_1LC1LG_0RA0LD_1LE---_1RF0RB_0LA0RB_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0LA0RD_1RE---_1LF0LB_0RA0LB_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13540_08 : ~halts (TM_from_str "1RB0LC_1LC1LG_0RA0LD_1LE---_1RF0RB_0LA0RB_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0LA0RD_1RE---_1LF0LB_0RA0LB_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13540_09 : ~halts (TM_from_str "1RB0LC_1LC1LG_0RA0LD_1LE---_1RF0RB_0LC0RB_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0LA0RD_1RE---_1LF0LB_0RC0LB_0RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13540_10 : ~halts (TM_from_str "1RB0LC_1LC1LG_0RA0LD_1LE---_1RF0RB_0LC0RB_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0LA0RD_1RE---_1LF0LB_0RC0LB_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13540_11 : ~halts (TM_from_str "1RB0LC_1LC1LG_0RA1LD_0LE0RD_1LF1LB_1RG---_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0LA1RD_0RE0LD_1RF1RB_1LG---_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13540_12 : ~halts (TM_from_str "1RB0LC_1LC1LG_1LD0RA_1RE0LG_1LF0RF_1RC---_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13540_13 : ~halts (TM_from_str "1RB0LC_1LC1LG_1LE1RD_0LB1LA_1LF---_1RA0LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_1RE1LD_0RB1RA_1RF---_1LA0RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13540_14 : ~halts (TM_from_str "1RB0LC_1LC1LG_1RE0RD_0LD1LB_1RD1RF_0RC0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
