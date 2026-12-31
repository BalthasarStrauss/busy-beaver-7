(* SBC7_19504.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19504) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RF1LA_1LA0RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LF1RA_1RA0LE_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RF1LE_1LA0RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LF1RE_1RA0LE_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19504_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LE0LB_1RF0LC_0RB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RE0RB_1LF0RC_0LB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_1LB0LC_1LA0RF_1RE1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_1RB0RC_1RA0LF_1LE1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_1RE0LC_1RB1LF_1RB0LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_1LE0RC_1LB1RF_1LB0RB_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RF_0LB0LC_1RB1LA_0LF0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LF_0RB0RC_1LB1RA_0RF0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RF_0LB0LC_1RB1LA_0LF1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LF_0RB0RC_1LB1RA_0RF1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RF_0LB0LC_1RB1LA_0LG0RD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LF_0RB0RC_1LB1RA_0RG0LD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RF_0LB0LC_1RB1LA_0LG1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LF_0RB0RC_1LB1RA_0RG1RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RF_0LB0LC_1RB1LE_0LF0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LF_0RB0RC_1LB1RE_0RF0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RF_0LB0LC_1RB1LE_0LF1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LF_0RB0RC_1LB1RE_0RF1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RF_0LB0LC_1RB1LE_0LG0RD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LF_0RB0RC_1LB1RE_0RG0LD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RF_0LB0LC_1RB1LE_0LG1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LF_0RB0RC_1LB1RE_0RG1RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RG_0LB0LC_1RB0LF_0RB1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LG_0RB0RC_1LB0RF_0LB1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19504_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RG_0LB0LC_1RB1LF_1RB0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1LG_0RB0RC_1LB1RF_1LB0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
