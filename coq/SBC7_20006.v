(* SBC7_20006.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20006) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20006_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LB1LF_0RA---_1LG0LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE1RD_1RB1RF_0LA---_1RG0RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20006_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LB1LF_1LA---_1LG0LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE1RD_1RB1RF_1RA---_1RG0RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20006_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LB1LF_1RA---_1LG0LG_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE1RD_1RB1RF_1LA---_1RG0RG_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20006_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LB1LF_1RA---_1LG0LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE1RD_1RB1RF_1LA---_1RG0RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20006_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LB1LG_0RF---_1RB0LD_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE1RD_1RB1RG_0LF---_1LB0RD_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20006_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LB1LG_1RF---_0LB0LD_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE1RD_1RB1RG_1LF---_0RB0RD_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20006_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG0LD_1LE1LA_1LA0LF_0LC1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RG0RD_1RE1RA_1RA0RF_0RC1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20006_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1RA1LE_0LB0LF_1LE0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RG1RD_1LA1RE_0RB0RF_1RE0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20006_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1RA1LE_0LB0LF_1LE0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RG1RD_1LA1RE_0RB0RF_1RE0RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20006_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_1LE0LF_0RD0LG_1RC---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_1RE0RF_0LD0RG_1LC---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20006_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_1LE0LG_0LC0LF_0LC1LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_1RE0RG_0RC0RF_0RC1RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20006_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_1LE0LG_1RB0LF_0LC1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_1RE0RG_1LB0RF_0RC1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20006_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_1LE0LG_1RB0LF_0LC1LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_1RE0RG_1LB0RF_0RC1RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20006_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_1LE1LA_0LF0LG_0RA---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_1RE1RA_0RF0RG_0LA---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20006_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_1LE1LA_0LF0LG_0RG---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_1RE1RA_0RF0RG_0LG---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
