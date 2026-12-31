(* SBC7_17554.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17554) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17554_00 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD0RA_1RB0LE_1LF1LG_0LD1LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD0LA_1LB0RE_1RF1RG_0RD1RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17554_01 : ~halts (TM_from_str "1RB0LG_1LB0RC_0LA0RD_1LE0RE_0LF1LA_1LG---_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_0RA0LD_1RE0LE_0RF1RA_1RG---_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_17554_02 : ~halts (TM_from_str "1RB0LG_1LB1RC_1RE1LD_0LF0LC_0RB0RB_---1RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1LC_1LE1RD_0RF0RC_0LB0LB_---1LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17554_03 : ~halts (TM_from_str "1RB0LG_1LC0LB_1LD1LA_1LE0RF_0RD0LB_1RD1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RB_1RD1RA_1RE0LF_0LD0RB_1LD1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17554_04 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LA0LD_1LE0RC_1RB1LF_0LC0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0RA0RD_1RE0LC_1LB1RF_0RC0LF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17554_05 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE0LD_0RB1LE_0LF0LC_1LA1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE0RD_0LB1RE_0RF0RC_1RA1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17554_06 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RE0LD_1LA---_1RE0LF_0RA1RD_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0LE0RD_1RA---_1LE0RF_0LA1LD_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17554_07 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LD1LA_1LE0LA_0LF0RE_1RA---_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0RD1RA_1RE0RA_0RF0LE_1LA---_0LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17554_08 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA1RB_0LB0RA_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA1LB_0RB0LA_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17554_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RA0RG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LA0LG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17554_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA0RE_1LF0LA_0RG---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA0LE_1RF0RA_0LG---_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17554_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA0RG_1LF0LA_0RG---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA0LG_1RF0RA_0LG---_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17554_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1LA---_0LF1LE_1RE0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1RA---_0RF1RE_1LE0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17554_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0LC0RG_1LF0LG_0RD---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0RC0LG_1RF0RG_0LD---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17554_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0RD_0LB0RD_1LF0RC_0LC---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0LD_0RB0LD_1RF0LC_0RC---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
