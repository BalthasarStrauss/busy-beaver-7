(* SBC7_15660.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15660) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15660_00 : ~halts (TM_from_str "1RB1LC_1RC1LB_1LD1RF_1RA0LE_1RA1LC_---0RG_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15660_01 : ~halts (TM_from_str "1RB1LC_1RC1LC_0LD0LD_1RE0RD_1LF1RB_---0LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RC_0RD0RD_1LE0LD_1RF1LB_---0RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15660_02 : ~halts (TM_from_str "1RB1LC_1RC1LC_0RD0RD_1LE1RB_0LF1LG_0LA0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RC_0LD0LD_1RE1LB_0RF1RG_0RA0RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15660_03 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD---_1LE0RF_0LB0LF_0LB1RG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RD_0LD---_1RE0LF_0RB0RF_0RB1LG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15660_04 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD0LG_1LE0RE_0LB1RF_0LA0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RD_0LD0RG_1RE0LE_0RB1LF_0RA0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15660_05 : ~halts (TM_from_str "1RB1LC_1RC1LE_0RD---_1LA1RE_0RG0LF_1RC1LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15660_06 : ~halts (TM_from_str "1RB1LC_1RC1LE_0RD---_1LE1RG_0LB0RF_0RA0LD_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15660_07 : ~halts (TM_from_str "1RB1LC_1RC1LE_0RD0LB_1LE1RF_1RA1RC_0RG---_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15660_08 : ~halts (TM_from_str "1RB1LC_1RC1LE_0RD0RC_1LE1RF_0LB0RF_1RA0LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15660_09 : ~halts (TM_from_str "1RB1LC_1RC1LE_0RD0RC_1RE1RG_0LB0RF_---0LD_1LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15660_10 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0LD_1LE1LC_1LF0RG_1LA1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RE_1RD0RD_1RE1RC_1RF0LG_1RA1LF_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15660_11 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0LG_0LF0RE_---0RC_0LA0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RE_1RD0RG_0RF0LE_---0LC_0RA0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15660_12 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0LG_0LF0RE_---0RC_0LA0LD_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RE_1RD0RG_0RF0LE_---0LC_0RA0RD_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15660_13 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0LG_0LF0RE_---0RC_0LA0LD_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RE_1RD0RG_0RF0LE_---0LC_0RA0RD_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15660_14 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0LG_0LF0RE_---0RC_0LA0LD_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RE_1RD0RG_0RF0LE_---0LC_0RA0RD_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
