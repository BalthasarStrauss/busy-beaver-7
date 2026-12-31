(* SBC7_14206.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14206) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14206_00 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1LE1LG_0LB0LD_0RG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1RE1RG_0RB0RD_0LG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14206_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1LE1LG_0RA0LD_0RC---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1RE1RG_0LA0RD_0LC---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14206_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1LE1LG_0RA0LD_1RE---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1RE1RG_0LA0RD_1LE---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14206_03 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1LE1LG_1RB0LD_0RC---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1RE1RG_1LB0RD_0LC---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14206_04 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1RC1LE_0LB0LG_0RC---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1LC1RE_0RB0RG_0LC---_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14206_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1RC1LE_0LB0LG_0RC---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1LC1RE_0RB0RG_0LC---_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14206_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1RC1LE_0LB0LG_0RC---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1LC1RE_0RB0RG_0LC---_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14206_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD0LD_1LE0RF_0RA0LG_1RE---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD0RD_1RE0LF_0LA0RG_1LE---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14206_08 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD1RC_1LF1LE_1LA0LD_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD1LC_1RF1RE_1RA0RD_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14206_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD1RC_1LF1LE_1LA0LD_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD1LC_1RF1RE_1RA0RD_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14206_10 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE0LD_0RB1LE_1LA1LG_0RE1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RE0RD_0LB1RE_1RA1RG_0LE1RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_14206_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LF0RD_0RF1RE_0RC0LB_1LA0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RF0LD_0LF1LE_0LC0RB_1RA0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [1] [1] [0;1;0] [1] [0;0;1;0;1;0] [0;0;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14206_12 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RA0LD_1LE0LF_1LA0LG_0RE---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LA0RD_1RE0RF_1RA0RG_0LE---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14206_13 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RA0LD_1LE0LG_0RA1LC_1RE0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LA0RD_1RE0RG_0LA1RC_1LE0RC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14206_14 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE---_0LB0LG_0RB1LE_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE---_0RB0RG_0LB1RE_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
