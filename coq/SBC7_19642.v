(* SBC7_19642.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19642) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19642_00 : ~halts (TM_from_str "1RB1LE_0LB1RC_1LD0RG_1LA1RD_0RC0LF_0LC1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1LC_1RD0LG_1RA1LD_0LC0RF_0RC1RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19642_01 : ~halts (TM_from_str "1RB1LE_0LB1RC_1RD---_1LA0RG_0RF1LE_0RA0LD_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19642_02 : ~halts (TM_from_str "1RB1LE_0LC---_0LA0RD_1LE1RF_0LF1RC_1RG0RB_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19642_03 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE---_0LF0RC_0RG1LF_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE---_0RF0LC_0LG1RF_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19642_04 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE1LG_1LC0LF_0RG0LB_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE1RG_1RC0RF_0LG0RB_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19642_05 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE1RA_1LC0LF_0RG1LF_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE1LA_1RC0RF_0LG1RF_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19642_06 : ~halts (TM_from_str "1RB1LE_0LC---_0LF1RD_0RE0LG_1LF0RF_0LA1LG_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RF1LD_0LE0RG_1RF0LF_0RA1RG_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19642_07 : ~halts (TM_from_str "1RB1LE_0LC---_0RD0RB_1LE1RG_0LF0RC_1RC0LA_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19642_08 : ~halts (TM_from_str "1RB1LE_0LC---_0RD0RB_1LE1RG_0LF0RC_1RC0LA_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19642_09 : ~halts (TM_from_str "1RB1LE_0LC---_0RE1LD_1RE1LG_1LG0RF_1RG0LA_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19642_10 : ~halts (TM_from_str "1RB1LE_0LC---_0RF0LD_1RE1LE_1RF0LA_1RG0RB_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19642_11 : ~halts (TM_from_str "1RB1LE_0LC---_0RG1RD_0RE0LG_0LF0RD_1RC0LA_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19642_12 : ~halts (TM_from_str "1RB1LE_0LC---_1LA0RD_1RC1LD_1LF0LG_0LA0LE_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1RA0LD_1LC1RD_1RF0RG_0RA0RE_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19642_13 : ~halts (TM_from_str "1RB1LE_0LC---_1RE0LD_1LC1RD_0LA1RF_1RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19642_14 : ~halts (TM_from_str "1RB1LE_0LC---_1RE0LD_1LC1RD_0LC1RF_1RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
