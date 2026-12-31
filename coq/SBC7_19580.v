(* SBC7_19580.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19580) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00010 d1=01010 d1a=01 *)
Lemma sbc7_19580_00 : ~halts (TM_from_str "1RB1LD_0RC1RA_1LD1LA_0LE0LF_0RB0LC_---0LG_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LA_1RD1RA_0RE0RF_0LB0RC_---0RG_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [1;1] [0] [0;0;0;1;0] [0;1;0;1;0] [1;1;1;1;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19580_01 : ~halts (TM_from_str "1RB1LD_0RC1RA_1LD1RB_0LE0RD_1LB1LF_1LG---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LA_1RD1LB_0RE0LD_1RB1RF_1RG---_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19580_02 : ~halts (TM_from_str "1RB1LD_0RC1RA_1RD1RF_1LB1LE_0LA0LG_1LA0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LA_1LD1LF_1RB1RE_0RA0RG_1RA0LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19580_03 : ~halts (TM_from_str "1RB1LD_0RC1RA_1RD1RF_1LB1LE_0LA0LG_1LA0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LA_1LD1LF_1RB1RE_0RA0RG_1RA0LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19580_04 : ~halts (TM_from_str "1RB1LD_0RC1RA_1RD1RF_1LB1LE_0LA1LG_1LA0RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LA_1LD1LF_1RB1RE_0RA1RG_1RA0LC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19580_05 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LF_0RA0RD_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RF_0LA0LD_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19580_06 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LF_0RA0RE_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RF_0LA0LE_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19580_07 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LF_1RB0RA_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RF_1LB0LA_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19580_08 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LF_1RB0RE_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RF_1LB0LE_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19580_09 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_0LF0RA_0RA---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_0RF0LA_0LA---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19580_10 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_0LF0RE_0RA---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_0RF0LE_0LA---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19580_11 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0LG---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0RG---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19580_12 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0RB---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0LB---_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19580_13 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1RC---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1LC---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19580_14 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_1LE0LF_0RB0RB_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_1RE0RF_0LB0LB_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
