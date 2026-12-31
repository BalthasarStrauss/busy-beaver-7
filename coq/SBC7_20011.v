(* SBC7_20011.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20011) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20011_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LB_1LF0LG_0LC---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RB_1RF0RG_0RC---_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20011_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LB_1LF0LG_0RA---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RB_1RF0RG_0LA---_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20011_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LB_1RF0LF_0LG1LD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RB_1LF0RF_0RG1RD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20011_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LC_1RA0LF_0LG1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RC_1LA0RF_0RG1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20011_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LF_0RD0LG_1RB---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RF_0LD0RG_1LB---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20011_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LG_0LC0LF_0LC1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RG_0RC0RF_0RC1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20011_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LG_0LC0LF_0LC1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RG_0RC0RF_0RC1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20011_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LG_1RB0LF_0LC1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RG_1LB0RF_0RC1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20011_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LE_1LA0LF_0LG1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RE_1RA0RF_0RG1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20011_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LB1LE_1LF0LF_0LG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RB1RE_1RF0RF_0RG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20011_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LB1LE_1LF0LF_0LG0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RB1RE_1RF0RF_0RG0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20011_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LB1LE_1LF0LF_0LG0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RB1RE_1RF0RF_0RG0RD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20011_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LB1LE_1LF0LF_0LG0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RB1RE_1RF0RF_0RG0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20011_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LB1LE_1LF0LF_0RG0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RB1RE_1RF0RF_0LG0RD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20011_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LB1LE_1LF0LF_0RG0LD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RB1RE_1RF0RF_0LG0RD_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
