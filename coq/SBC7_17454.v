(* SBC7_17454.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17454) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17454_00 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_1LE0RG_0RF0LF_0LC1LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LA0RD_1RE0LG_0LF0RF_0RC1RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17454_01 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_1LE0RG_1RB0LF_0LC1LA_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LA0RD_1RE0LG_1LB0RF_0RC1RA_1LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17454_02 : ~halts (TM_from_str "1RB---_1LC0RF_0RA1LD_1LE0LG_0LC0LD_0LC1LA_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LA1RD_1RE0RG_0RC0RD_0RC1RA_1LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17454_03 : ~halts (TM_from_str "1RB---_1LC0RF_0RA1LD_1RE1RB_1LG0LF_0LC1LE_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LA1RD_1LE1LB_1RG0RF_0RC1RE_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17454_04 : ~halts (TM_from_str "1RB---_1LC0RF_0RC0LD_1LE1LF_1LF0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LC0RD_1RE1RF_1RF0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17454_05 : ~halts (TM_from_str "1RB---_1LC0RF_0RD0LD_1LE1LA_1LF0LG_1RB1RA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LD0RD_1RE1RA_1RF0RG_1LB1LA_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17454_06 : ~halts (TM_from_str "1RB---_1LC0RF_0RE1LD_0LC1LG_1LB0LF_1RA0RE_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LE1RD_0RC1RG_1RB0RF_1LA0LE_0RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G D [0] [1] [0;1;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17454_07 : ~halts (TM_from_str "1RB---_1LC0RF_0RF0LD_1LE1LA_1RB0LG_1RB1RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LF0RD_1RE1RA_1LB0RG_1LB1LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17454_08 : ~halts (TM_from_str "1RB---_1LC0RF_0RF0LD_1LE1LF_1LC0LG_1RB1LA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LF0RD_1RE1RF_1RC0RG_1LB1RA_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17454_09 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE0LG_0LB0LD_1RB1LA_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE0RG_0RB0RD_1LB1RA_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17454_10 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE0LG_0LC0LD_1RB1LA_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE0RG_0RC0RD_1LB1RA_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17454_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE1LA_0RD0LG_1RB0RG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LF0RD_1RE1RA_0LD0RG_1LB0LG_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17454_12 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0LC_1RE1LF_0RB0LA_0LE1LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0RC_1LE1RF_0LB0RA_0RE1RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17454_13 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RC_1RE1LF_0RB0LC_0LE0LA_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0LC_1LE1RF_0LB0RC_0RE0RA_0RD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17454_14 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1RC_1LA1RE_1LF0LF_1LB1LE_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD1LC_1RA1LE_1RF0RF_1RB1RE_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
