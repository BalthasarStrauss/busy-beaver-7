(* SBC7_19333.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19333) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19333_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF1LF_0RA0LB_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF1RF_0LA0RB_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19333_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF1LF_0RA0LB_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF1RF_0LA0RB_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_19333_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1RD1LF_0RA0LB_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1LD1RF_0LA0RB_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19333_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1RD1LF_0RA0LB_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1LD1RF_0LA0RB_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19333_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1RD1LF_0RA0LB_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1LD1RF_0LA0RB_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19333_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1RD1LF_0RA0LB_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1LD1RF_0LA0RB_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19333_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA0LD_1LE0LG_1LA0LF_0LC0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA0RD_1RE0RG_1RA0RF_0RC0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19333_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA0LD_1LE0LG_1RA0LF_0LC0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA0RD_1RE0RG_1LA0RF_0RC0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19333_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA0LD_1LE1LG_1LA0LF_0LC0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA0RD_1RE1RG_1RA0RF_0RC0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19333_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA1LD_1LE0LG_0LB0LD_1RB1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA1RD_1RE0RG_0RB0RD_1LB1RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19333_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA1LD_1LE1LG_0LB0LD_1RB1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA1RD_1RE1RG_0RB0RD_1LB1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19333_11 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA1LD_1LE1LG_0LB0LD_1RB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA1RD_1RE1RG_0RB0RD_1LB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19333_12 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA1LD_1RE---_0LG0LF_0LC1LE_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA1RD_1LE---_0RG0RF_0RC1RE_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19333_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RF1LD_1LE0LG_0RA0LC_0LB1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LF1RD_1RE0RG_0LA0RC_0RB1LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19333_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RF1LD_1LE1LG_0RA0LC_0LB1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LF1RD_1RE1RG_0LA0RC_0RB1LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
