(* SBC7_19874.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19874) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19874_00 : ~halts (TM_from_str "1RB1LF_1LC0LF_1LG0LD_1RE1RF_1LA---_0LB0RG_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_1RG0RD_1LE1LF_1RA---_0RB0LG_0LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19874_01 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RA0LD_1RE0LA_1RB---_0LD0RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19874_02 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RD0LD_1RE0LA_1RB0RG_0LD0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19874_03 : ~halts (TM_from_str "1RB1LF_1LC0LG_0LF0RD_---1RE_1LA0RG_1RB---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RG_0RF0LD_---1LE_1RA0LG_1LB---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19874_04 : ~halts (TM_from_str "1RB1LF_1LC0LG_0LF0RD_1LA1RE_1LA0RC_1RB---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RG_0RF0LD_1RA1LE_1RA0LC_1LB---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19874_05 : ~halts (TM_from_str "1RB1LF_1LC0LG_0LF0RD_1LF1RE_1LA0RC_1RB---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RG_0RF0LD_1RF1LE_1RA0LC_1LB---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19874_06 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LD0RD_0LF1RE_1LA0RG_1RB---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RG_1RD0LD_0RF1LE_1RA0LG_1LB---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19874_07 : ~halts (TM_from_str "1RB1LF_1LC0LG_1RE0LD_1LB0RC_0LF0RE_0RC0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RG_1LE0RD_1RB0LC_0RF0LE_0LC0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19874_08 : ~halts (TM_from_str "1RB1LF_1LC0LG_1RE0LD_1LB0RE_0LF0RE_0RC1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RG_1LE0RD_1RB0LE_0RF0LE_0LC1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19874_09 : ~halts (TM_from_str "1RB1LF_1LC0RA_---0LD_1LE0RA_1LA0LG_1RD1LD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---0RD_1RE0LA_1RA0RG_1LD1RD_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19874_10 : ~halts (TM_from_str "1RB1LF_1LC0RA_---0LD_1LE0RF_1LA0LG_1RB1LD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---0RD_1RE0LF_1RA0RG_1LB1RD_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19874_11 : ~halts (TM_from_str "1RB1LF_1LC0RA_---0LD_1LE1LE_1LA0LG_1RB0LE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---0RD_1RE1RE_1RA0RG_1LB0RE_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19874_12 : ~halts (TM_from_str "1RB1LF_1LC0RA_---1LD_1LE1LG_0RA0LD_1RB0LB_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---1RD_1RE1RG_0LA0RD_1LB0RB_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19874_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_---1LD_1LE1LG_0RB0LD_1RB0LB_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---1RD_1RE1RG_0LB0RD_1LB0RB_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19874_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LA0LD_1LE0RC_1RB0RA_1LG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RA0RD_1RE0LC_1LB0LA_1RG---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
