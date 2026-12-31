(* SBC7_17823.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17823) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17823_00 : ~halts (TM_from_str "1RB0LC_1LC0LD_0RA1LD_0LE1RE_1RC1LF_---1LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RD_0LA1RD_0RE1LE_1LC1RF_---1RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17823_01 : ~halts (TM_from_str "1RB0LC_1LC0LE_0RA1LD_0LC1LF_1RC1RE_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RE_0LA1RD_0RC1RF_1LC1LE_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17823_02 : ~halts (TM_from_str "1RB0LC_1LC0LE_0RB1RD_1LE0RD_1LF1LG_0RC1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RE_0LB1LD_1RE0LD_1RF1RG_0LC1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17823_03 : ~halts (TM_from_str "1RB0LC_1LC0LG_0LE1RD_0RF0LA_1RD1LB_1LC0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RG_0RE1LD_0LF0RA_1LD1RB_1RC0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17823_04 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1RC_0LF1LE_0RA0LD_0LG0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1LC_0RF1RE_0LA0RD_0RG0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17823_05 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1RC_0LF1LE_0RA0LD_1LG1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1LC_0RF1RE_0LA0RD_1RG1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17823_06 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_1LG0RB_0RD1LF_0LA---_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_1RG0LB_0LD1RF_0RA---_0LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_17823_07 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LG0LD_1RE0RA_0RF1LF_1LG0LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RG0RD_1LE0LA_0LF1RF_1RG0RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;1;0] [0] [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;0] [0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17823_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LE1RD_0LA0RB_0LG0LF_1RA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RE1LD_0RA0LB_0RG0RF_1LA1RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17823_09 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LB_0LE0LD_1RF0RA_0LE1RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RB_0RE0RD_1LF0LA_0RE1LG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17823_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17823_11 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LB_0LE0LF_1RF0RA_0LE1RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RB_0RE0RF_1LF0LA_0RE1LG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17823_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_1LE0LB_1LA1LG_0RA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1RD_1RE0RB_1RA1RG_0LA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17823_13 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RD1LD_0RE1LA_1RC0LF_0LG---_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0LD1RD_0LE1RA_1LC0RF_0RG---_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17823_14 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0LE0RB_1RG1LF_0LE0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0RE0LB_1LG1RF_0RE0RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
