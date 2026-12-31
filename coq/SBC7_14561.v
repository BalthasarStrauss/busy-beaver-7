(* SBC7_14561.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14561) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14561_00 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA0LE_1LD1LF_0LG0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA0RE_1RD1RF_0RG0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14561_01 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA0LE_1LD1LF_0LG0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA0RE_1RD1RF_0RG0LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14561_02 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA0LE_1LD1LF_0LG0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA0RE_1RD1RF_0RG0LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14561_03 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA0LE_1LD1LF_0LG0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA0RE_1RD1RF_0RG0LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14561_04 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA0LE_1LD1LF_0LG0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA0RE_1RD1RF_0RG0LD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14561_05 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA0LE_1LD1LF_0LG0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA0RE_1RD1RF_0RG0LD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14561_06 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA0LE_1LD1LF_0LG0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA0RE_1RD1RF_0RG0LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14561_07 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA0LE_1LD1LF_1LG0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA0RE_1RD1RF_1RG0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14561_08 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA0LE_1LD1LF_1LG0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA0RE_1RD1RF_1RG0LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14561_09 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA0LE_1LD1LF_1LG0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA0RE_1RD1RF_1RG0LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14561_10 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA0LE_1LD1LF_1LG0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA0RE_1RD1RF_1RG0LD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14561_11 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_1LA0LF_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_1RA0RF_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14561_12 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LF_1LE---_0RA1LF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RF_1RE---_0LA1RF_1RA0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14561_13 : ~halts (TM_from_str "1RB0RB_0RC1RC_0RD0LA_1LE1RF_0LF---_1RC0LG_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14561_14 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD0RG_0RE0LA_1RC0LF_1LE1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
