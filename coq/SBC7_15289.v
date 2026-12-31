(* SBC7_15289.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15289) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15289_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1LD_1RC1LE_0LB0LF_1LG0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1RD_1LC1RE_0RB0RF_1RG0RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15289_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1LD_1RE1LF_---1LD_0LB0LG_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1RD_1LE1RF_---1RD_0RB0RG_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15289_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1LD_1RE1LF_---1LD_0LB0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1RD_1LE1RF_---1RD_0RB0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15289_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1LD_1RE1LF_---1LD_0LB0LG_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1RD_1LE1RF_---1RD_0RB0RG_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15289_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1LD_1RE1LF_---1LD_0LB0LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1RD_1LE1RF_---1RD_0RB0RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15289_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LD_1LE0RG_0RA0LF_0LC1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RD_1RE0LG_0LA0RF_0RC1LB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15289_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LD_1RE1LF_1LD1LG_1LE0LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RD_1LE1RF_1RD1RG_1RE0RC_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15289_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LD_1RE1LG_0RF0RA_---1LC_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RD_1LE1RG_0LF0LA_---1RC_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15289_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1LE0LF_0RB0RB_0LE0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1RE0RF_0LB0LB_0RE0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15289_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RE0LF_0LC0RE_1LA0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LE0RF_0RC0LE_1RA0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat A F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15289_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE0LD_0RB---_0LF0LG_1LD0RE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE0RD_0LB---_0RF0RG_1RD0LE_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15289_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE0LD_0RB0RB_1LD0LF_0LD0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE0RD_0LB0LB_1RD0RF_0RD0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15289_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE0LD_0RB0RG_0LF0LC_1LD0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE0RD_0LB0LG_0RF0RC_1RD0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15289_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE0LD_0RB0RG_0LF0LC_1LD0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE0RD_0LB0LG_0RF0RC_1RD0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15289_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE0LD_0RB0RG_0LF0LC_1LD0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE0RD_0LB0LG_0RF0RC_1RD0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
