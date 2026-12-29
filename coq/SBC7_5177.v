(* SBC7_5177.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5177) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5177_00 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RB_0LE1RG_1RB1LF_0LB1LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LB_0RE1LG_1LB1RF_0RB1RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5177_01 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RF_0LE1RG_1RB1LC_0RC1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LF_0RE1LG_1LB1RC_0LC1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5177_02 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RF_0LE1RG_1RF1LC_0RC1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LF_0RE1LG_1LF1RC_0LC1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5177_03 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_0LF1LD_1RG1LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_0RF1RD_1LG1RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5177_04 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0LG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0RG_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5177_05 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RC_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LC_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5177_06 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB1LB_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB1RB_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5177_07 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB1LD_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB1RD_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5177_08 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB1LG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB1RG_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5177_09 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB1RG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB1LG_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5177_10 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0LG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0RG_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5177_11 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RC_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LC_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5177_12 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB1LB_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB1RB_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5177_13 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB1LD_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB1RD_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5177_14 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB1LE_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB1RE_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
