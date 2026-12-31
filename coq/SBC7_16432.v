(* SBC7_16432.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16432) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_16432_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LD_0RB1LA_0RF---_0LB0LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RD_0LB1RA_0LF---_0RB0RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16432_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LD_0RB1LA_1LA---_0LB0RG_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RD_0LB1RA_1RA---_0RB0LG_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16432_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LD_0RB1LA_1LA0LG_0LB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RD_0LB1RA_1RA0RG_0RB0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16432_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LD_0RB1LA_1LA0LG_0LB1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RD_0LB1RA_1RA0RG_0RB1LE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_16432_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LD_0RB1LA_1LD---_0LB0LG_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RD_0LB1RA_1RD---_0RB0RG_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16432_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LD_0RB1LA_1LD---_0LB0LG_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RD_0LB1RA_1RD---_0RB0RG_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16432_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LD_0RB1LA_1LD---_0LB0LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RD_0LB1RA_1RD---_0RB0RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_16432_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LD_0RB1LA_1LD---_0LB0LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RD_0LB1RA_1RD---_0RB0RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16432_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LD_0RB1LA_1RC---_0LB0RG_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RD_0LB1RA_1LC---_0RB0LG_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16432_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LD_0RB1LA_1RC0LG_0LB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RD_0LB1RA_1LC0RG_0RB0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16432_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LD_0RB1LA_1RC0LG_0LB1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RD_0LB1RA_1LC0RG_0RB1LE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16432_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RD0LB_0LA1RE_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16432_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RE1LD_0RE0RF_0LB0RA_0LD1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16432_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LA0LB_1RB1LA_0LD0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_1RA0RB_1LB1RA_0RD0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16432_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LA0LB_1RB1LA_0LD0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_1RA0RB_1LB1RA_0RD0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
