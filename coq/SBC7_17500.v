(* SBC7_17500.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17500) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17500_00 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_0RG1LF_0LA0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_0LG1RF_0RA0RD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17500_01 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RE0LD_1LB0LG_0LC1RF_1LE0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LE0RD_1RB0RG_0RC1LF_1RE0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17500_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LC1LG_0RF0LA_0RB1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_1RE1RD_0RC1RG_0LF0RA_0LB1LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17500_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB1LF_0RA1RA_0LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_1LE0RD_1RB1RF_0LA1LA_0RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17500_04 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB1LF_1LE1RA_0LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_1LE0RD_1RB1RF_1RE1LA_0RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17500_05 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB1LG_0RA1RA_0LC1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_1LE0RD_1RB1RG_0LA1LA_0RC1LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17500_06 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB1LG_0RA1RB_0LC0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_1LE0RD_1RB1RG_0LA1LB_0RC0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17500_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_1LB---_1RF1LE_0RA1LA_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0RE0RD_1RB---_1LF1RE_0LA1RA_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17500_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_1LB---_1RF1LF_0RA0LD_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0RE0RD_1RB---_1LF1RF_0LA0RD_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_17500_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0LD_1LE0RA_1LB---_0LC0RD_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LF0RD_1RE0LA_1RB---_0RC0LD_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17500_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RE1LD_1RE0RC_1LB0RF_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17500_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RA0LF_0LC1LG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LA0RF_0RC1RG_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17500_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1LC_1LF0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE1RC_1RF0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17500_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RB0LE_1LF0LG_1LD1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LB0RE_1RF0RG_1RD1LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17500_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LD_1LE1RE_0LF0LC_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RD_1RE1LE_0RF0RC_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
