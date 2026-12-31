(* SBC7_17914.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17914) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17914_00 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_1LE1LA_1RC1LF_0LC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_1RE1RA_1LC1RF_0RC1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17914_01 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RF0LD_0LE0RC_1LB0LE_---1RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LF0RD_0RE0LC_1RB0RE_---1LG_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E C [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17914_02 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RF0LD_0LE0RC_1LB1LD_---1RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LF0RD_0RE0LC_1RB1RD_---1LG_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [1] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17914_03 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RF0LD_1LE0LC_1RC1LG_0RA---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LF0RD_1RE0RC_1LC1RG_0LA---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17914_04 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RF0LD_1LE1LA_0LC1LG_1RC---_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LF0RD_1RE1RA_0RC1RG_1LC---_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17914_05 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_1LE0RD_0RE1LF_0LC0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LG0RD_1RE0LD_0LE1RF_0RC0RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17914_06 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_1LE1LA_0RE1LF_0LC0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LG0RD_1RE1RA_0LE1RF_0RC0RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17914_07 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_1LE1LA_0RE1LF_0LC0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LG0RD_1RE1RA_0LE1RF_0RC0RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17914_08 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_1LE1LA_0RE1LF_0LC1LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LG0RD_1RE1RA_0LE1RF_0RC1RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17914_09 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_1LE1LA_1RC1LF_0LC1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LG0RD_1RE1RA_1LC1RF_0RC1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17914_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_1LE1LA_1RC1LF_0LC1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LG0RD_1RE1RA_1LC1RF_0RC1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17914_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_1LE1LA_1RC1LF_0LC1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LG0RD_1RE1RA_1LC1RF_0RC1RB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17914_12 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_1LE1LA_1RC1LF_0LC1LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LG0RD_1RE1RA_1LC1RF_0RC1RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17914_13 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_1LE1LA_1RC1LF_0LC1LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LG0RD_1RE1RA_1LC1RF_0RC1RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17914_14 : ~halts (TM_from_str "1RB0RD_1LC0RB_0RE1LD_1LA0LG_1RB1LF_0LC1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_0LE1RD_1RA0RG_1LB1RF_0RC1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
