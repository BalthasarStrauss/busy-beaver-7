(* SBC7_15653.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15653) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15653_00 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1RE_1LE1RF_0LB0RG_0RE1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15653_01 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1RE_1LE1RF_0LB1RA_0RG---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15653_02 : ~halts (TM_from_str "1RB1LC_1RC0LC_1RD0RA_1RE0LF_0LA1RG_---1LD_0RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15653_03 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD1LE_0LF0RE_1RB0RC_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RD1RE_0RF0LE_1LB0LC_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15653_04 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD1LE_0LF0RE_1RB0RC_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RD1RE_0RF0LE_1LB0LC_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15653_05 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD1LF_0LA1RE_0RC0LB_0LG0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RD1RF_0RA1LE_0LC0RB_0RG0LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15653_06 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD1LF_0LA1RE_0RC0LB_0LG0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RD1RF_0RA1LE_0LC0RB_0RG0LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_15653_07 : ~halts (TM_from_str "1RB1LC_1RC0LD_1RD0RC_1LE1RA_1RD0LF_1LG0LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1LD0LC_1RE1LA_1LD0RF_1RG0RE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15653_08 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LD0RG_---1LE_1LG1LF_0LA0RB_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RE_1RD0LG_---1RE_1RG1RF_0RA0LB_1LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G G E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15653_09 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD0RC_1LB0RG_1RF0LE_0LF1LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15653_10 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD0RC_1LB1LE_1LB1RF_0LB0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15653_11 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD0RC_1LE0RG_1LB1RF_0LB1LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15653_12 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD0RC_1LE0RG_1LF0LE_1RC0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15653_13 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD0RC_1LE0RG_1RF0LE_0LF1LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15653_14 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD0RF_1LE0RG_1LB0LE_1RD0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
