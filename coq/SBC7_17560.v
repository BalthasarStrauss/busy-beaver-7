(* SBC7_17560.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17560) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17560_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE0LG_1LC1LF_1RD---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE0RG_1RC1RF_1LD---_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17560_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE1LG_1LC0LF_0LC---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE1RG_1RC0RF_0RC---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17560_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE1LG_1LC0LF_0LC1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE1RG_1RC0RF_0RC1RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17560_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE1LG_1LC0LF_0LC1LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE1RG_1RC0RF_0RC1RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17560_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1LB_1LC0LF_0LC1LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE1RB_1RC0RF_0RC1RG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17560_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1LB_1LC0LG_1LC0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE1RB_1RC0RG_1RC0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17560_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1LE_1LC0LF_0LC1LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE1RE_1RC0RF_0RC1RG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17560_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1LE_1LC0LF_0LC1LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE1RE_1RC0RF_0RC1RG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17560_08 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LC---_1LF0LA_1RE0RG_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RE1RD_0RC---_1RF0RA_1LE0LG_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17560_09 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LE0LD_0LC---_0LF0LA_1RE0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RE0RD_0RC---_0RF0RA_1LE0LA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17560_10 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG1LD_1LE---_0LF0LB_1RE0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RG1RD_1RE---_0RF0RB_1LE0LA_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D B [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17560_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE1LF_1LA0LA_0RA0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_1RE1RF_1RA0RA_0LA0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17560_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE1LF_1LA0LA_1RA0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_1RE1RF_1RA0RA_1LA0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17560_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE1LF_1RA0LA_1RA0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_1RE1RF_1LA0RA_1LA0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17560_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RF0LD_1RA1LE_1LG0LF_1LD0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LF0RD_1LA1RE_1RG0RF_1RD0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
