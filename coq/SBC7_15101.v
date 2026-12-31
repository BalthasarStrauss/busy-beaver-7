(* SBC7_15101.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15101) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15101_00 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LA0RD_1RE---_1LF0RG_1RF0LC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15101_01 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LE1RD_1LE1LF_1RA0RD_0LB---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15101_02 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RB1LA_1RE---_1LF0RF_0RB0LA_1LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_15101_03 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RD0LD_0RE0LB_1RF0RE_1LD0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15101_04 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15101_05 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15101_06 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15101_07 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15101_08 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15101_09 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RG0LD_0LE1LF_1RF1LB_0RB---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LD_1LG0RD_0RE1RF_1LF1RB_0LB---_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15101_10 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RD1LC_1RF1LA_1LD1LB_---1RA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15101_11 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RD1LD_1LA1LF_1LB1RC_0RA---_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15101_12 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RE0LD_1LA---_1LF0RF_1LA0RD_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_0LE0RD_1RA---_1RF0LF_1RA0LD_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15101_13 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RE0LD_1LA---_1LF0RF_1LA1LC_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_0LE0RD_1RA---_1RF0LF_1RA1RC_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15101_14 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RE0LD_1LA---_1LF0RF_1LA1RC_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_0LE0RD_1RA---_1RF0LF_1RA1LC_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
