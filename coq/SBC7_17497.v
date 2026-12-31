(* SBC7_17497.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17497) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17497_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA0RE_0LF0LA_0RA---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA0LE_0RF0RA_0LA---_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17497_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RD1LB_1LA0LD_0RF---_1RB0RG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LD1RB_1RA0RD_0LF---_1LB0LG_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17497_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1LA---_0LF1LE_0RA0RE_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1RA---_0RF1RE_0LA0LE_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17497_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0RD_0LB1LC_1LF0RC_0LC---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0LD_0RB1RC_1RF0LC_0RC---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17497_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_1LC---_0RA0LF_0RC0RG_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA1RD_1RC---_0LA0RF_0LC0LG_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17497_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_1LC---_0RA0LF_0RC1LA_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA1RD_1RC---_0LA0RF_0LC1RA_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17497_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1RD_0LF1LE_1LG0RC_---1LC_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA1LD_0RF1RE_1RG0LC_---1RC_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17497_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0LD_0LC0RA_0RF0LA_1LG1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE0RD_0RC0LA_0LF0RA_1RG1RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17497_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0LD_0LC0RA_1RF0LA_0LD0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE0RD_0RC0LA_1LF0RA_0RD0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17497_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0LD_0LC0RE_0RF0LA_1RB1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE0RD_0RC0LE_0LF0RA_1LB1RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17497_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1RA0LF_1RA---_1LD0LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LA0RD_1LA0RF_1LA---_1RD0RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17497_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE0LD_1LA---_0LF1LE_0RA0RA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE0RD_1RA---_0RF1RE_0LA0LA_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17497_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA1LD_1RE1LA_0LB0LF_0LC1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LA1RD_1LE1RA_0RB0RF_0RC1RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17497_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA0RD_0LB1RE_0LC---_1LG0RC_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA0LD_0RB1LE_0RC---_1RG0LC_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_17497_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_1LE0LA_0RB---_1LG0RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LA0RD_1RE0RA_0LB---_1RG0LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [0;1;1] [0] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;0;1] 15000%N. Qed.
