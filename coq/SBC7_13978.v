(* SBC7_13978.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13978) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13978_00 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD---_1LE1LG_0LF0RA_0LG0LF_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD---_1RE1RG_0RF0LA_0RG0RF_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13978_01 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RD_0LA0RB_0LF0LG_1LC1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LD_0RA0LB_0RF0RG_1RC1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13978_02 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RD_0LA0RB_0LF0LG_1LC1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LD_0RA0LB_0RF0RG_1RC1RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13978_03 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RD_0LA0RB_0LF0LG_1RE1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LD_0RA0LB_0RF0RG_1LE1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13978_04 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RD_0LA0RB_0LF0LG_1RE1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LD_0RA0LB_0RF0RG_1LE1RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13978_05 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1LF_1LE---_0RB1LC_0RB1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1RF_1RE---_0LB1RC_0LB1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13978_06 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RA_0LA0RA_0RF1LE_0RG1RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13978_07 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RA_0LA0RG_0RF1LE_0LB1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13978_08 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RA_0LA0RG_0RF1LE_0LB1RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13978_09 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RA_0LA0RG_0RF1LE_1LD1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13978_10 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA---_0RC0LB_1RG0RD_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13978_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA---_0RC0LB_1RG0RD_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13978_12 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA---_0RC0LB_1RG0RD_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13978_13 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA---_0RC0LB_1RG0RD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13978_14 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA---_0RC0LB_1RG1RD_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
