(* SBC7_5188.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5188) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5188_00 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE---_1RB1LF_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5188_01 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE---_1RB1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5188_02 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE---_1RB1LF_0LG1LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG1RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5188_03 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE---_1RB1LF_0LG1LD_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG1RD_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5188_04 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE---_1RB1LF_0LG1LE_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG1RE_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5188_05 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE---_1RB1LF_0LG1LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG1RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5188_06 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE---_1RB1LF_0LG1RB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG1LB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5188_07 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE---_1RG1LF_0LG0RB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE---_1LG1RF_0RG0LB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5188_08 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE---_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE---_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5188_09 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE---_1RG1LF_0LG1LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE---_1LG1RF_0RG1RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5188_10 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE---_1RG1LF_0LG1LD_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE---_1LG1RF_0RG1RD_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5188_11 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE---_1RG1LF_0LG1LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE---_1LG1RF_0RG1RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5188_12 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE---_1RG1LF_0LG1RB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE---_1LG1RF_0RG1LB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5188_13 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE0LD_1RB1LF_1LG---_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE0RD_1LB1RF_1RG---_1RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5188_14 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RB_0LE0LF_1RB1LC_0RF0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LB_0RE0RF_1LB1RC_0LF0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
