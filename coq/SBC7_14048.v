(* SBC7_14048.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14048) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14048_00 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1RB_1RE1RG_0RB1RE_1RA0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_14048_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1RB_1RE1RG_0RB1RG_1RA0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14048_02 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1RD_0RG0LA_0RB---_1RE1LC_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14048_03 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD0LD_0LE1LA_0LF0RC_1RA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_0LD0RD_0RE1RA_0RF0LC_1LA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14048_04 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD0LD_0LE1LA_0LF0RC_1RA1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_0LD0RD_0RE1RA_0RF0LC_1LA1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14048_05 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD0LD_0RE0LA_0LF0RG_1RG1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14048_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD0LD_0RE0LA_0LF0RG_1RG1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14048_07 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD1LB_0RB1LE_0LF0LC_1RD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_0LD1RB_0LB1RE_0RF0RC_1LD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14048_08 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD1LB_0RB1LE_0LF0RE_1RD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_0LD1RB_0LB1RE_0RF0LE_1LD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14048_09 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RE0LD_1RE1RG_0RB0LF_0RG0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14048_10 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0LD0RE_1RA0LF_0LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RC_0RD0LE_1LA0RF_0RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14048_11 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0LE1LA_0LF0RA_1RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RC_0RE1RA_0RF0LA_1LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14048_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0LE1LA_0LF0RA_1RD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RC_0RE1RA_0RF0LA_1LD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14048_13 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0LE1LA_0LF0RE_0RA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RC_0RE1RA_0RF0LE_0LA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14048_14 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0LE1LA_0LF0RE_0RA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RC_0RE1RA_0RF0LE_0LA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
