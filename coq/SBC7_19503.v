(* SBC7_19503.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19503) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19503_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LE_---0RG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB1RE_---0LG_0RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19503_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LE_---0RG_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB1RE_---0LG_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19503_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LE_---0RG_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB1RE_---0LG_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19503_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LE_0LG0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB1RE_0RG0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19503_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RB0LF_0RB---_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LB0RF_0LB---_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19503_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RB0LF_0RB0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LB0RF_0LB0RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19503_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RB0LF_0RB1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LB0RF_0LB1RD_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19503_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RB0LF_0RG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LB0RF_0LG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19503_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RB1LF_0RF1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LB1RF_0LF1RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19503_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RB1LF_0RF1LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LB1RF_0LF1RE_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19503_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RB1LF_1RB---_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LB1RF_1LB---_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19503_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RB1LF_1RB0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LB1RF_1LB0RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19503_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RB1LF_1RB0RD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LB1RF_1LB0LD_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19503_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RB1LF_1RE1RB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LB1RF_1LE1LB_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19503_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RB1LF_1RF0RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LB1RF_1LF0LE_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
