(* SBC7_17546.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17546) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17546_00 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RB_0LE1RB_---1LA_1LG0LD_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LB_0RE1LB_---1RA_1RG0RD_1LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17546_01 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RD_1RB---_1LF1RE_1LG1LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LD_1LB---_1RF1LE_1RG1RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17546_02 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_0RA0LE_1LA0RF_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_0LA0RE_1RA0LF_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17546_03 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_1RC0LE_1LA0RA_0LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_1LC0RE_1RA0LA_0RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17546_04 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RD0RB_1LE1LA_1LA1LE_0LE0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_1LD0LB_1RE1RA_1RA1RE_0RE0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17546_05 : ~halts (TM_from_str "1RB0LF_1LC0LD_---0RD_0LA1RE_1LA1RB_1LG0RG_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_---0LD_0RA1LE_1RA1LB_1RG0LG_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17546_06 : ~halts (TM_from_str "1RB0LF_1LC0LD_0LG0RD_0LA1RE_1LA1RB_1LB0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_0RG0LD_0RA1LE_1RA1LB_1RB0LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17546_07 : ~halts (TM_from_str "1RB0LF_1LC0LD_0LG0RD_0LA1RE_1LA1RB_1LB1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_0RG0LD_0RA1LE_1RA1LB_1RB1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17546_08 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LG0RD_0LA1RE_1LA1RB_1LB0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1RG0LD_0RA1LE_1RA1LB_1RB0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17546_09 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LG0RD_0LA1RE_1LA1RB_1LB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1RG0LD_0RA1LE_1RA1LB_1RB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17546_10 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LG0RD_0LA1RE_1LA1RB_1LB1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1RG0LD_0RA1LE_1RA1LB_1RB1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17546_11 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LG0RD_0LA1RE_1LA1RB_1LB1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1RG0LD_0RA1LE_1RA1LB_1RB1LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17546_12 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RE1LD_0RB1LG_0LA0RC_1RA---_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1LE1RD_0LB1RG_0RA0LC_1LA---_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17546_13 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA---_0RE0RA_1LG1LG_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA---_0LE0LA_1RG1RG_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17546_14 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA---_1RB0RE_1LG1LB_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA---_1LB0LE_1RG1RB_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
