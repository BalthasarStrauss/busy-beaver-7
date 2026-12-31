(* SBC7_15610.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15610) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15610_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB1RE_1RB1LF_1RB0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB1LE_1LB1RF_1LB0RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15610_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RB_1LB0LF_0LC1RE_0RE0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LB_1RB0RF_0RC1LE_0LE0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15610_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RB_1LB0LF_0LC1RE_0RE1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LB_1RB0RF_0RC1LE_0LE1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15610_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RB_1LB0LF_0LC1RE_1LD0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LB_1RB0RF_0RC1LE_1RD0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15610_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RB_1LB0LF_0LC1RE_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LB_1RB0RF_0RC1LE_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15610_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RB_1LB0LF_0LC1RE_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LB_1RB0RF_0RC1LE_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15610_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RB_1LB0LF_1LA1RE_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LB_1RB0RF_1RA1LE_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15610_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RB_1LB0LF_1LA1RE_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LB_1RB0RF_1RA1LE_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15610_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RE_0LB0LC_0LF1LA_0RA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LE_0RB0RC_0RF1RA_0LA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15610_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RE_0LB0LC_0LF1LA_0RA1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LE_0RB0RC_0RF1RA_0LA1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15610_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RG_1RE0RA_1RF1RB_1RA---_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15610_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB0LF_1RB1LA_0RD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB0RF_1LB1RA_0LD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15610_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB0LF_1RB1LA_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB0RF_1LB1RA_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15610_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB0LF_1RB1LA_1LC0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB0RF_1LB1RA_1RC0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15610_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB0LF_1RB1LA_1LE0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB0RF_1LB1RA_1RE0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
