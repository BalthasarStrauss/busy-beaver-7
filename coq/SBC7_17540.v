(* SBC7_17540.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17540) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17540_00 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0RG_1LA0LF_1LD1LF_0LA0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD0LG_1RA0RF_1RD1RF_0RA0LF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17540_01 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RA_1LE1RD_1LF1LA_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LA_1RE1LD_1RF1RA_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17540_02 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD0RA_1LE1RD_1LF1LA_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD0LA_1RE1LD_1RF1RA_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17540_03 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD0RC_1LA0LF_1LD1LG_0LA1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD0LC_1RA0RF_1RD1RG_0RA1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17540_04 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD0RG_1LA0LF_1LD1LF_0LA1RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD0LG_1RA0RF_1RD1RF_0RA1LB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17540_05 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RF_0LA0LD_1RA1LC_0LE1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LF_0RA0RD_1LA1RC_0RE1LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_17540_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_1LE1LG_0LB1LF_0LD---_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LG_1RE1RG_0RB1RF_0RD---_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_17540_07 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1LF_1LA1RB_1LC0RG_0LA0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1RF_1RA1LB_1RC0LG_0RA0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17540_08 : ~halts (TM_from_str "1RB0LE_1LB0RC_1LE0RD_1LA1RF_0LD1LF_0LG1LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_1RE0LD_1RA1LF_0RD1RF_0RG1RC_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17540_09 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_0LE0LB_1RD0RF_1RG1LF_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0RD1RC_0RE0RB_1LD0LF_1LG1RF_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17540_10 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RD1RC_1LA0RC_1LF1LD_---0LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RF_1LD1LC_1RA0LC_1RF1RD_---0RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17540_11 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LE0LG_1RB0LF_0LC0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA0RD_1RE0RG_1LB0RF_0RC0LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17540_12 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LE0RF_1RB0LF_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA0RD_1RE0LF_1LB0RF_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=111 d1=011 d1a=- *)
Lemma sbc7_17540_13 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RB1LD_0LB1LE_1RF1LG_1RA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LB1RD_0RB1RE_1LF1RG_1LA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G E [1] [1] [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17540_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_1RA0LF_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_1LA0RF_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
