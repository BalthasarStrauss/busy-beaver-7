(* SBC7_20200.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20200) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20200_00 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_1RG0LE_0RG0RF_0LE0RG_1LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20200_01 : ~halts (TM_from_str "1RB1RE_0LC0LA_0RG0RD_1LA---_0RF0LE_1LD1RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_20200_02 : ~halts (TM_from_str "1RB1RE_0LC0LB_0RC1LD_1RA1LF_1RD0RG_1LC0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20200_03 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RA---_0RF0LA_1RG0RD_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20200_04 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RA---_0RF0LG_1RG0RD_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20200_05 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RA---_0RF0RF_1RG0RD_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20200_06 : ~halts (TM_from_str "1RB1RE_0LC0LC_0LG1LD_0RA---_0RF0LB_1LC0RC_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RC_0RG1RD_0LA---_0LF0RB_1RC0LC_1LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20200_07 : ~halts (TM_from_str "1RB1RE_0LC0LC_1RD1LC_1RA1LB_0RF0RG_1LB0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20200_08 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA1LB_1RF---_0RG0RD_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20200_09 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA1LB_1RF---_0RG0RD_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20200_10 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA1LB_1RF---_0RG0RD_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20200_11 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA1LB_1RF---_0RG0RD_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20200_12 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA1LB_1RF---_1RG0RD_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20200_13 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA1LB_1RF---_1RG0RD_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20200_14 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA1LB_1RF---_1RG0RD_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
