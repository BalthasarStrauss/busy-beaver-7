(* SBC7_20172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_20172_00 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RD1LB_0RA1RD_0LB0LF_1RD0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LD1RB_0LA1LD_0RB0RF_1LD0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20172_01 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1LE0RA_1LB1RE_1LB0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1RE0LA_1RB1LE_1RB0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20172_02 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1LE0RA_1LB1RE_1LB0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1RE0LA_1RB1LE_1RB0RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20172_03 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1LE0RA_1LB1RE_1LB0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1RE0LA_1RB1LE_1RB0RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20172_04 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RA_1LB0LA_1LB0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LA_1RB0RA_1RB0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20172_05 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RA_1LB0LA_1LB0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LA_1RB0RA_1RB0RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20172_06 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RA_1LB0LA_1LB0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LA_1RB0RA_1RB0RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20172_07 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RA_1LB1RE_1LB0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LA_1RB1LE_1RB0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20172_08 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RA_1LB1RE_1LB0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LA_1RB1LE_1RB0RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20172_09 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RA_1LB1RE_1LB0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LA_1RB1LE_1RB0RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_20172_10 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RD1LB_1RB0RE_1RA1RF_1RG0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1LD1RB_1LB0LE_1LA1LF_1LG0RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20172_11 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LE0RD_0LF1RC_0LA1RE_---1RG_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RG_1RE0LD_0RF1LC_0RA1LE_---1LG_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20172_12 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LE0RD_1LF1RC_0LA1RE_---1LG_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RG_1RE0LD_1RF1LC_0RA1LE_---1RG_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20172_13 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LF0RD_0RB0LE_0RF1LG_1RC1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20172_14 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0LF0RF_1RE1RG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
