(* SBC7_19623.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19623) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19623_00 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1LB_0LG0LA_1LF0RC_0LA---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1RB_0RG0RA_1RF0LC_0RA---_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19623_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1LB_0LG0LA_1LF0RC_0LA---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1RB_0RG0RA_1RF0LC_0RA---_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19623_02 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1LF_1LC0LD_1RB1LA_---1LG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1RF_1RC0RD_1LB1RA_---1RG_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19623_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1LF_1LC0LD_1RB1LE_---1LG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1RF_1RC0RD_1LB1RE_---1RG_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19623_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RB_1LF0RC_0RD1LE_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LB_1RF0LC_0LD1RE_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19623_05 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_0LE0LA_0RF1LG_0LC1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_0RE0RA_0LF1RG_0RC1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19623_06 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RF_0LC0LC_1RC0RG_0RD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_19623_07 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RF_1RA0LC_0RC---_0RD0RG_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19623_08 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RF_1RA0LC_0RC---_0RD0RG_1LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19623_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1LC_0LC0RA_0RF0LC_1RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19623_10 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1LC_0LC0RA_0RF0LC_1RB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19623_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1LC_0LC0RA_0RF0LC_1RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19623_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1LC_0LC0RA_0RG0RF_0LD---_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19623_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1LC_0LC0RA_1RF0RF_0LD0LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19623_14 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1LC_0LC0RA_1RF0RF_0LD1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
