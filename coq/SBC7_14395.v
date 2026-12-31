(* SBC7_14395.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14395) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14395_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LB0LD_1LA0LF_0RB1LA_0RD1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RB0RD_1RA0RF_0LB1RA_0LD1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14395_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LB0LD_1LA0LF_0RB1LA_1RC1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RB0RD_1RA0RF_0LB1RA_1LC1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14395_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LB0LD_1LA0LF_0RB1LF_0RD1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RB0RD_1RA0RF_0LB1RF_0LD1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14395_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LC0LD_1LA0LF_0RB0LF_0RD1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RC0RD_1RA0RF_0LB0RF_0LD1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14395_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LC0LD_1LA0LF_0RB0LF_0RD1LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RC0RD_1RA0RF_0LB0RF_0LD1RC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14395_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LC0LD_1LA0LF_0RB1LA_0RD1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RC0RD_1RA0RF_0LB1RA_0LD1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14395_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LC0LD_1LA0LF_0RB1LA_0RD1LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RC0RD_1RA0RF_0LB1RA_0LD1RC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14395_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LC0LD_1LA0LF_0RB1LF_0RD1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RC0RD_1RA0RF_0LB1RF_0LD1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14395_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LC0LD_1LA0LF_0RB1LF_0RD1LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RC0RD_1RA0RF_0LB1RF_0LD1RC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14395_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0LD_0LC0RE_0RF0LA_1RB1LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE0RD_0RC0LE_0LF0RA_1LB1RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14395_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0LD_0LC0RE_0RF0LA_1RB1LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE0RD_0RC0LE_0LF0RA_1LB1RA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14395_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_1LA0RE_0RB1LA_1LA---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0RD_1RA0LE_0LB1RA_1RA---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14395_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_1LA1LA_0RB1LA_1LA---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0RD_1RA1RA_0LB1RA_1RA---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14395_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_1LA1LE_0RB1LA_1LA---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0RD_1RA1RE_0LB1RA_1RA---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14395_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_1LA1LG_0RB1LA_1LA---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0RD_1RA1RG_0LB1RA_1RA---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
