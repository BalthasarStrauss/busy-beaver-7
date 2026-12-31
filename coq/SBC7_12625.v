(* SBC7_12625.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12625) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12625_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_0LD1RB_0LC---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_0RD1LB_0RC---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12625_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_0RG1RB_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_0LG1LB_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12625_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1LF0LA_---1RB_1LA0LG_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_1RF0RA_---1LB_1RA0RG_0LG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12625_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1LF0LA_0RC1RB_0LC---_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_1RF0RA_0LC1LB_0RC---_0LG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12625_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12625_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LE_0LC0LF_0LG0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RE_0RC0RF_0RG0RD_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12625_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1RA1LE_0LC0LF_1LG0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1LA1RE_0RC0RF_1RG0RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12625_07 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LA1RD_0RE0LF_1LC0RC_0LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RD_0RA1LD_0LE0RF_1RC0LC_0RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12625_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RG_1LF1LD_1RE0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LG_1RF1RD_1LE0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12625_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0LA0LF_1LD0LB_0LA0RG_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_0RA0RF_1RD0RB_0RA0LG_0LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12625_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0LA0LG_1LD1LF_0LA0RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_0RA0RG_1RD1RF_0RA0LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12625_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0LA1RG_1LD1LB_0LA1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_0RA1LG_1RD1RB_0RA1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12625_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_0LA0RD_0LF0RD_0RC0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_0RA0LD_0RF0LD_0LC0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12625_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RB_0RF1RG_1LD0LE_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12625_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA---_0LB1LF_0RF1RG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA---_0RB1RF_0LF1LG_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
