(* SBC7_16585.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16585) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16585_00 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RG_0LE0RB_1RF0LF_0RC0LF_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16585_01 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RG_1LE0RB_0RG1RF_0RC0LF_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16585_02 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RG_1LE0RF_0RG1RF_0RC0LF_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16585_03 : ~halts (TM_from_str "1RB1RA_0RC0LA_0RD0RB_1LD1LE_0LF0LG_0LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_0LD0LB_1RD1RE_0RF0RG_0RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16585_04 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LC1LD_0LE0LF_1LA0RA_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RC1RD_0RE0RF_1RA0LA_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16585_05 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LC1LD_0LE0LF_1LA0RA_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RC1RD_0RE0RF_1RA0LA_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16585_06 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LC1LD_0LE0LG_0LF0RA_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RC1RD_0RE0RG_0RF0LA_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16585_07 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LC1LD_0LE0LG_0LF0RA_1RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RC1RD_0RE0RG_0RF0LA_1LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16585_08 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LC1LD_0LE0LG_0LF0RA_1RD---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RC1RD_0RE0RG_0RF0LA_1LD---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16585_09 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LC1LD_0LE0LG_0LF0RE_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RC1RD_0RE0RG_0RF0LE_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16585_10 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LC1LD_0LE0LG_1LF0RA_0LA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RC1RD_0RE0RG_1RF0LA_0RA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16585_11 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LC1LD_0LE0LG_1LF0RA_0RE---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RC1RD_0RE0RG_1RF0LA_0LE---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16585_12 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LC1LD_0LE0LG_1LF0RA_1RB---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RC1RD_0RE0RG_1RF0LA_1LB---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16585_13 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LC1LD_0LE0LG_1LF0RF_1RB---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RC1RD_0RE0RG_1RF0LF_1LB---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16585_14 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD0RF_0LE0RB_---1LF_1LA0RG_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.
