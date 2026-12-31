(* SBC7_14109.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14109) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14109_00 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LA0RD_1RE0RG_1LB0RD_1LD---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_0RA0LD_1LE0LG_1RB0LD_1RD---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14109_01 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LA0RD_1RE1LB_1LB0RD_1LG---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_0RA0LD_1LE1RB_1RB0LD_1RG---_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14109_02 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LA0RD_1RE1LB_1LB0RD_1LG---_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_0RA0LD_1LE1RB_1RB0LD_1RG---_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14109_03 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LA0RD_1RE1LB_1LB0RD_1LG---_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_0RA0LD_1LE1RB_1RB0LD_1RG---_1LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14109_04 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LE0RD_1LC0LB_1RA1LG_---0RE_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_0RE0LD_1RC0RB_1LA1RG_---0LE_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14109_05 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LE0RD_1LC0LB_1RA1LG_---0RE_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_0RE0LD_1RC0RB_1LA1RG_---0LE_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14109_06 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LE0RD_1LC0LB_1RA1LG_---0RE_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_0RE0LD_1RC0RB_1LA1RG_---0LE_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14109_07 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LE0RD_1LC0LB_1RA1LG_---0RE_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_0RE0LD_1RC0RB_1LA1RG_---0LE_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14109_08 : ~halts (TM_from_str "1RB0LF_0LC0LF_0RC0RD_1RE0LG_1LB0RG_1LD---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_0LC0LD_1LE0RG_1RB0LG_1RD---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14109_09 : ~halts (TM_from_str "1RB0LF_0LC0LF_1LE0RD_1RC1LD_0RC1LF_1LB1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_1RE0LD_1LC1RD_0LC1RF_1RB1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14109_10 : ~halts (TM_from_str "1RB0LF_0LC0LF_1RD1LB_0RE0RF_1RA1RC_0RE0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14109_11 : ~halts (TM_from_str "1RB0LF_0LC0LF_1RD1LB_0RE0RF_1RA1RC_0RE1LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14109_12 : ~halts (TM_from_str "1RB0LF_0LC0LF_1RD1LB_0RE0RF_1RA1RC_0RE1LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14109_13 : ~halts (TM_from_str "1RB0LF_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA1LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14109_14 : ~halts (TM_from_str "1RB0LF_0LC0LG_0LA0RD_1RE0LC_1LA1RB_1LD---_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_0RA0LD_1LE0RC_1RA1LB_1RD---_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
