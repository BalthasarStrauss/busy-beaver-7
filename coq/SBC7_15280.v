(* SBC7_15280.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15280) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15280_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_1LB1LF_---0LD_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_1RB1RF_---0RD_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15280_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0RC_0LB0LF_1LD0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0LC_0RB0RF_1RD0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15280_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0RF_0LB0LD_0LG---_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0LF_0RB0RD_0RG---_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15280_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0RG_0LB0LF_1LE0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0LG_0RB0RF_1RE0RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15280_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0RG_0LB0LF_1LE0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0LG_0RB0RF_1RE0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15280_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0RG_0LB0LF_1RG0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0LG_0RB0RF_1LG0RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15280_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LE_0LB0LF_1LD0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RE_0RB0RF_1RD0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15280_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LF_0LB0LD_---0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RF_0RB0RD_---0LG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15280_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LF_0LB0LD_---0RG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RF_0RB0RD_---0LG_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15280_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LF_0LF0LD_0LG0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RF_0RF0RD_0RG0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15280_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LF_0LF0LD_0LG0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RF_0RF0RD_0RG0LE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15280_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LF_0LF0LD_0RG0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RF_0RF0RD_0LG0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15280_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LF_0LF0LD_1LG0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RF_0RF0RD_1RG0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15280_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LF_0RD1LG_1LB0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RF_0LD1RG_1RB0LG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15280_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_0LC0LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_0RC0RC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
