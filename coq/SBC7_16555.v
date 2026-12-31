(* SBC7_16555.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16555) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_16555_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_0LC0RD_0RF---_1RC1RB_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_0RC0LD_0LF---_1LC1LB_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [1] [1;0;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_16555_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_0LC0RF_0RF---_1RC1RB_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_0RC0LF_0LF---_1LC1LB_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [1] [1;0;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_16555_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_0LC0RF_0RF---_1RC1RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_0RC0LF_0LF---_1LC1LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [1] [1;0;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16555_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1LE_0LA1RB_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1RE_0RA1LB_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16555_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1LE_0LB1RB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1RE_0RB1LB_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16555_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LB0LD_1LA0LF_0RB0LF_0RD1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RB0RD_1RA0RF_0LB0RF_0LD1RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16555_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LB0LD_1LA0LF_0RB0LF_0RD1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RB0RD_1RA0RF_0LB0RF_0LD1RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16555_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LB0LD_1LA0LF_0RB1LA_0RD1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RB0RD_1RA0RF_0LB1RA_0LD1RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16555_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LB0LD_1LA0LF_0RB1LA_0RD1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RB0RD_1RA0RF_0LB1RA_0LD1RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16555_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LB0LD_1LA0LF_0RB1LA_1RC1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RB0RD_1RA0RF_0LB1RA_1LC1RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16555_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LB0LD_1LA0LF_0RB1LA_1RC1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RB0RD_1RA0RF_0LB1RA_1LC1RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16555_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LB0LD_1LA0LF_0RB1LF_0RD1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RB0RD_1RA0RF_0LB1RF_0LD1RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16555_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LB0LD_1LA0LF_0RB1LF_0RD1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RB0RD_1RA0RF_0LB1RF_0LD1RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16555_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LC0LD_1LA0LF_0RB0LF_0RD1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RC0RD_1RA0RF_0LB0RF_0LD1RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16555_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LC0LD_1LA0LF_0RB0LF_0RD1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RC0RD_1RA0RF_0LB0RF_0LD1RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
