(* SBC7_16560.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16560) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16560_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0LE0RA_0LB0RE_1RA0RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16560_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16560_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC0RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16560_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0RD_---0RA_1RA1RG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16560_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0RE_0LC0RA_1RA0LE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16560_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC1RG_---0RA_1RA0LG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16560_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1RE0LB_1LB0RA_1RA0LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16560_07 : ~halts (TM_from_str "1RB1LG_1LC0RG_0RA0LD_0LE0LF_1RF1LB_0RB---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LG_0LA0RD_0RE0RF_1LF1RB_0LB---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16560_08 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LA0LD_0RE---_0RF0LC_1RB0LB_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LG_1RA0RD_0LE---_0LF0RC_1LB0RB_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1;0] [1] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16560_09 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RA_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LA_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16560_10 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LE0LD_0LC---_1LF0LF_1LG0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LG_1RE0RD_0RC---_1RF0RF_1RG0LA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16560_11 : ~halts (TM_from_str "1RB1LG_1LC0RG_1RD0LC_0LE0RF_0LB0RE_1RB---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16560_12 : ~halts (TM_from_str "1RB1LG_1LC1LA_0LF0RD_0RA1LE_0LC0RB_1LD0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RA_0RF0LD_0LA1RE_0RC0LB_1RD0RC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16560_13 : ~halts (TM_from_str "1RB1LG_1LC1LA_0LF0RD_0RA1LE_0LC1LA_1LD0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RA_0RF0LD_0LA1RE_0RC1RA_1RD0RC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_16560_14 : ~halts (TM_from_str "1RB1LG_1LC1LA_0RD1LB_---0RE_1RA0RF_1RC0LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RA_0LD1RB_---0LE_1LA0LF_1LC0RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [0;1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
