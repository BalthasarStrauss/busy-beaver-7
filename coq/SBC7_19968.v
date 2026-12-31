(* SBC7_19968.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19968) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19968_00 : ~halts (TM_from_str "1RB1LG_1LC0RA_---1LD_1RE1RA_0LD0LF_0LC1LE_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_---1RD_1LE1LA_0RD0RF_0RC1RE_0RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19968_01 : ~halts (TM_from_str "1RB1LG_1LC0RA_---1LD_1RE1RA_0LD0LF_0LC1LE_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_---1RD_1LE1LA_0RD0RF_0RC1RE_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19968_02 : ~halts (TM_from_str "1RB1LG_1LC0RA_---1LD_1RE1RA_0LD0LF_0LC1LE_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_---1RD_1LE1LA_0RD0RF_0RC1RE_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19968_03 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LA0LD_1LE0RC_1RB1LF_0LC0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0RA0RD_1RE0LC_1LB1RF_0RC0LF_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19968_04 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LA0LD_1LE1RB_1RB1LF_0LC0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0RA0RD_1RE1LB_1LB1RF_0RC0LF_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19968_05 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LF1LD_1LE---_0LB0LF_1LG0LG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0RF1RD_1RE---_0RB0RF_1RG0RG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19968_06 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LF1LD_1LE0LG_0LB0LD_1RE---_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0RF1RD_1RE0RG_0RB0RD_1LE---_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19968_07 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LF1LD_1LE1LF_0LB0LD_0RG0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0RF1RD_1RE1RF_0RB0RD_0LG0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19968_08 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LF1LD_1LE1LG_0LB0LD_0RA---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0RF1RD_1RE1RG_0RB0RD_0LA---_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19968_09 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LF1LD_1LE1LG_0LB0LD_0RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0RF1RD_1RE1RG_0RB0RD_0LG---_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19968_10 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LF1LD_1LE1LG_0LB0LD_1RE---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0RF1RD_1RE1RG_0RB0RD_1LE---_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19968_11 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RD1LD_1LE1RF_0LB0LD_0LA---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LD1RD_1RE1LF_0RB0RD_0RA---_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19968_12 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_1LB0RF_1LA0RD_0LC1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_1RB0LF_1RA0LD_0RC1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19968_13 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_1LB0RF_1LA1RD_0LC1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_1RB0LF_1RA1LD_0RC1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19968_14 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_1LE1LA_0RD0LF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_1RE1RA_0LD0RF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
