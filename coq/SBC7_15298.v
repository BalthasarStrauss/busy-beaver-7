(* SBC7_15298.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15298) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE1LE_0LB0LF_0LG0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE1RE_0RB0RF_0RG0RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE1LE_0LB0LF_0RE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE1RE_0RB0RF_0LE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE1LE_0LB0LF_1LC0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE1RE_0RB0RF_1RC0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE1LE_0LB0LF_1LD0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE1RE_0RB0RF_1RD0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE1LE_0LB0LF_1LG0LD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE1RE_0RB0RF_1RG0RD_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE1LE_0LB0LF_1LG0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE1RE_0RB0RF_1RG0RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE1LF_0LB0LD_0LG0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE1RF_0RB0RD_0RG0LE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE1LF_0LB0LD_1LG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE1RF_0RB0RD_1RG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE1LF_0LB0LD_1LG0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE1RF_0RB0RD_1RG0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1RC1LE_0LB0LF_0LG0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1LC1RE_0RB0RF_0RG0RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1RC1LE_0LB0LF_0RE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1LC1RE_0RB0RF_0LE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1RC1LE_0LB0LF_1LC0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1LC1RE_0RB0RF_1RC0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1RC1LE_0LB0LF_1LD0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1LC1RE_0RB0RF_1RD0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1RC1LE_0LB0LF_1LG0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1LC1RE_0RB0RF_1RG0RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15298_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1RE1LF_---1LD_0LB0LG_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1LE1RF_---1RD_0RB0RG_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
