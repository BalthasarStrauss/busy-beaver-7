(* SBC7_17797.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17797) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17797_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC0RF_0RF1RG_1RB1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC0LF_0LF1LG_1LB1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17797_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC1LA_0RF---_1LE0RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC1RA_0LF---_1RE0LG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17797_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_0LB0RD_1LF0RC_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0LD_0RB0LD_1RF0LC_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17797_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_0LB0RD_1LF0RC_0LC1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0LD_0RB0LD_1RF0LC_0RC1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17797_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LC_1LE0LG_1RA0RA_0LB1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RC_1RE0RG_1LA0LA_0RB1LA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17797_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LC_1LE0LG_1RA0RA_0LB1RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RC_1RE0RG_1LA0LA_0RB1LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17797_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA0LG_1RB1RE_0LC1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1RA0RG_1LB1LE_0RC1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17797_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LD_0LE0LG_1RF0LC_0RB0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RD_0RE0RG_1LF0RC_0LB0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17797_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_0LF1LE_0RA0LD_0LG---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_0RF1RE_0LA0RD_0RG---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17797_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_1LE1LE_0RA0LD_0LG---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_1RE1RE_0LA0RD_0RG---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17797_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_1LE1LE_0RA0LD_0LG---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_1RE1RE_0LA0RD_0RG---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17797_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_1RB1LE_0RA0LD_0LG---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_1LB1RE_0LA0RD_0RG---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17797_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RE0LD_1LA1LG_1RB1RA_0LC1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LE0RD_1RA1RG_1LB1LA_0RC1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17797_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RE0LD_1LA1LG_1RB1RE_0LC1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LE0RD_1RA1RG_1LB1LE_0RC1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_17797_14 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1LD_1LE1LE_1RB1LG_0RA1RF_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_---1RD_1RE1RE_1LB1RG_0LA1LF_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G E [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.
