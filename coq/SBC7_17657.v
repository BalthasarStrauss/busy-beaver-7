(* SBC7_17657.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17657) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17657_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LC_1LA0LF_0LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RC_1RA0RF_0RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17657_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LC_1LA0LF_0LG---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RC_1RA0RF_0RG---_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17657_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LF0RE_0LD0LE_1LA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RF0LE_0RD0RE_1RA0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17657_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1LD_1LF0RE_0LC0RE_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA1RD_1RF0LE_0RC0LE_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17657_04 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RA_1LB1LE_1LA0LF_1LG1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1LA_1RB1RE_1RA0RF_1RG1RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17657_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RB_1LE1LB_0LG0LF_0RE1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LB_1RE1RB_0RG0RF_0LE1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17657_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RB_1LE1LB_1LG0LF_0LA1LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LB_1RE1RB_1RG0RF_0RA1RC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17657_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0LC0LE_1LF0RF_0LG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0RC0RE_1RF0LF_0RG1LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17657_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_1LB0LE_1LF0RF_0LG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_1RB0RE_1RF0LF_0RG1LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C E [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_17657_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD1RC_1LE1LF_1RD0LB_1LD1LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_0LD1LC_1RE1RF_1LD0RB_1RD1RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17657_10 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LB---_0RE0LC_1LF0RF_0LG1LD_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0RB---_0LE0RC_1RF0LF_0RG1RD_1LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17657_11 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD0RF_0LF1LE_1LB0RF_1RD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_1RD0LF_0RF1RE_1RB0LF_1LD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_17657_12 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RA_0RA1LE_1LF---_0LA0LG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LA_0LA1RE_1RF---_0RA0RG_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E F [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17657_13 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RB_1LE1LB_0LC1RB_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LB_1RE1RB_0RC1LB_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat B E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17657_14 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RB_1LE1LB_0RB1RB_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LB_1RE1RB_0LB1LB_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat B E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
