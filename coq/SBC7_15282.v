(* SBC7_15282.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15282) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15282_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1RE1LF_---1LD_0LB0LG_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1LE1RF_---1RD_0RB0RG_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15282_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1RE1LF_---1LD_0LB0LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1LE1RF_---1RD_0RB0RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15282_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1RD_1LE1LD_0LB0LF_1LE0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1LD_1RE1RD_0RB0RF_1RE0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15282_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1RD_1LE1LD_0LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1LD_1RE1RD_0RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15282_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD0LC_1LE0RA_1LF0LG_0LB0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD0RC_1RE0LA_1RF0RG_0RB0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15282_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD0LC_1LE1RF_1LF0LG_0LB0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD0RC_1RE1LF_1RF0RG_0RB0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15282_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD0LC_1LE1RF_1LF1LG_0LB0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD0RC_1RE1LF_1RF1RG_0RB0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15282_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD0LD_1LE0RA_1LB0LF_0LG1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD0RD_1RE0LA_1RB0RF_0RG1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15282_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD0LD_1LE1LG_1RF0LF_0LC0RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD0RD_1RE1RG_1LF0RF_0RC0LB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15282_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD1LD_1LE0RA_0LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD1RD_1RE0LA_0RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15282_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD1LD_1LE0RA_0LB0LF_1LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD1RD_1RE0LA_0RB0RF_1RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15282_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD1LD_1LE1LF_0LB0LD_1LG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD1RD_1RE1RF_0RB0RD_1RG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15282_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD1LD_1LE1LF_0LB0LD_1LG0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD1RD_1RE1RF_0RB0RD_1RG0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15282_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD1LD_1LE1RE_0LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD1RD_1RE1LE_0RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15282_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD1LD_1LE1RE_0LB0LF_1LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD1RD_1RE1LE_0RB0RF_1RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
