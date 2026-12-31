(* SBC7_16394.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16394) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16394_00 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0LB_1RE0RG_1LB---_1LG0LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0RB_1LE0LG_1RB---_1RG0RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16394_01 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0LB_1RE0RG_1LB---_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0RB_1LE0LG_1RB---_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16394_02 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0LB_1RE0RG_1LB---_1LG0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0RB_1LE0LG_1RB---_1RG0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16394_03 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0LB_1RE0RG_1LB---_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0RB_1LE0LG_1RB---_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16394_04 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0LB_1RE0RG_1LB---_1LG1LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0RB_1LE0LG_1RB---_1RG1RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16394_05 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0LB_1RE0RG_1LB---_1RA1LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0RB_1LE0LG_1RB---_1LA1RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16394_06 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0RD_1RE0RG_1LB---_1LG0LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0LD_1LE0LG_1RB---_1RG0RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16394_07 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0RD_1RE0RG_1LB---_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0LD_1LE0LG_1RB---_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16394_08 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0RD_1RE0RG_1LB---_1LG1LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0LD_1LE0LG_1RB---_1RG1RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16394_09 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0RD_1RE0RG_1LB---_1RA1LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0LD_1LE0LG_1RB---_1LA1RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16394_10 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD1LA_1RE0RG_1LB---_1LG0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD1RA_1LE0LG_1RB---_1RG0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16394_11 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD1LA_1RE0RG_1LC---_1LG0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD1RA_1LE0LG_1RC---_1RG0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16394_12 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD1RA_1RE0RG_1LB---_1LG0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD1LA_1LE0LG_1RB---_1RG0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16394_13 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LB0RD_1RE0RG_1LB---_1LG0LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_1RB0LD_1LE0LG_1RB---_1RG0RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16394_14 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LB0RD_1RE0RG_1LB---_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_1RB0LD_1LE0LG_1RB---_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
