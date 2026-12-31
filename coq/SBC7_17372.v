(* SBC7_17372.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17372) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17372_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1LD_1LE0RG_0LB0LD_0RB---_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1RD_1RE0LG_0RB0RD_0LB---_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17372_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1LD_1LE1LG_0LB0LD_0RD---_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1RD_1RE1RG_0RB0RD_0LD---_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17372_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1LD_1LE1LG_0LB0LD_1RE---_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1RD_1RE1RG_0RB0RD_1LE---_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17372_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF0LD_1RE---_1LF0LF_0RA1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF0RD_1LE---_1RF0RF_0LA1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17372_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RF1LD_1LE0LG_0RA0LC_0LB1RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LF1RD_1RE0RG_0LA0RC_0RB1LE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17372_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RG0LD_1LE1LA_0RA0LC_1RE---_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LG0RD_1RE1RA_0LA0RC_1LE---_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17372_06 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RD1LD_1LE0LC_1LF0RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LD1RD_1RE0RC_1RF0LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17372_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG1LD_0RE---_1RG0LF_0LC0RG_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG1RD_0LE---_1LG0RF_0RC0LG_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17372_08 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RB1LD_1LE1LB_1LF0RF_0RA0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LB1RD_1RE1RB_1RF0LF_0LA0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17372_09 : ~halts (TM_from_str "1RB1LB_0LC0RD_0LD0LD_1RE1LG_1RF0LF_1LA0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_0RD0RD_1LE1RG_1LF0RF_1RA0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F C [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17372_10 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LG1LD_0RB---_1RF1LB_1LF0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RG1RD_0LB---_1LF1RB_1RF0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17372_11 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0LA_1LE0RG_---1LF_1LB0LA_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0RA_1RE0LG_---1RF_1RB0RA_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17372_12 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LG_1RB0LF_1RA1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RG_1LB0RF_1LA1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17372_13 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RG_0LE---_0LF0LD_1LA1LC_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD1LG_0RE---_0RF0RD_1RA1RC_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17372_14 : ~halts (TM_from_str "1RB1LB_1LC0LD_1RE1RB_1RE0RD_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RD_1LE1LB_1LE0LD_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
