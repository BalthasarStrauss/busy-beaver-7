(* SBC7_7267.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7267) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7267_00 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_0LE0LG_1RB0LF_1LC1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_0RE0RG_1LB0RF_1RC1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7267_01 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_0LE0LG_1RB0LF_1LC1LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_0RE0RG_1LB0RF_1RC1RC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7267_02 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_0LE0LG_1RB0LF_1LC1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_0RE0RG_1LB0RF_1RC1RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_7267_03 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_0LE0LG_1RB0LF_1LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_0RE0RG_1LB0RF_1RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7267_04 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_0LE0LG_1RB0LF_1LC1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_0RE0RG_1LB0RF_1RC1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7267_05 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_0LE0LG_1RB0LF_1LG0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_0RE0RG_1LB0RF_1RG0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7267_06 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_0LE0LG_1RB0LF_1LG0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_0RE0RG_1LB0RF_1RG0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7267_07 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_0LE0LG_1RB0LF_1LG1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_0RE0RG_1LB0RF_1RG1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7267_08 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_0LE0LG_1RB0LF_1LG1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_0RE0RG_1LB0RF_1RG1RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7267_09 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_0LE0LG_1RB0LF_1LG1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_0RE0RG_1LB0RF_1RG1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=0011 *)
Lemma sbc7_7267_10 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_1LE0LD_0LF1LA_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_1RE0RD_0RF1RA_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=10011 *)
Lemma sbc7_7267_11 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_1LE0LD_0LF1LF_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_1RE0RD_0RF1RF_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_7267_12 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_1LE0LD_0LF1RB_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_1RE0RD_0RF1LB_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_7267_13 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_1LE0LD_0LF1RD_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_1RE0RD_0RF1LD_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7267_14 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE0LG_1RB1LF_0LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
