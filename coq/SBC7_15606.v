(* SBC7_15606.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15606) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15606_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0RE0LF_1RB1LE_1LD1LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0LE0RF_1LB1RE_1RD1RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15606_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_1LB0LG_1LG0LF_0RA1RG_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_1RB0RG_1RG0RF_0LA1LG_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111110 d1=101110 d1a=- *)
Lemma sbc7_15606_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_1LE1RF_0RD1LG_0RG0LE_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_1RE1LF_0LD1RG_0LG0RE_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B D [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15606_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_1RB0LF_1RB1LA_1LD1LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_1LB0RF_1LB1RA_1RD1RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15606_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_1RB0LF_1RB1LD_1LD1LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_1LB0RF_1LB1RD_1RD1RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15606_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_1RB0LF_1RB1LE_1LD1LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_1LB0RF_1LB1RE_1RD1RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15606_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_1RE1LG_1LD0LF_0RA1RD_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_1LE1RG_1RD0RF_0LA1LD_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15606_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1LF1LA_0RG1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1RF1RA_0LG1RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15606_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB1RA_1RB1LA_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB1LA_1LB1RA_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15606_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB1RA_1RB1LA_1LD1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB1LA_1LB1RA_1RD1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15606_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB1RA_1RB1LE_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB1LA_1LB1RE_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15606_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB1RA_1RB1LE_1LD1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB1LA_1LB1RE_1RD1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15606_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB1RF_1RB1LA_---1LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB1LF_1LB1RA_---1RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15606_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB1RF_1RB1LE_---1LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB1LF_1LB1RE_---1RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15606_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB1RF_1RB1LE_---1LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB1LF_1LB1RE_---1RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
