(* SBC7_6568.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6568) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6568_00 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6568_01 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC0LE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6568_02 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC0LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6568_03 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC0LG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6568_04 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6568_05 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC1RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6568_06 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC1RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6568_07 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC1RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6568_08 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6568_09 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RD_0LE0RD_1RG1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LD_0RE0LD_1LG1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6568_10 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RD_0LE0RG_1RG1LF_0LB1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LD_0RE0LG_1LG1RF_0RB1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6568_11 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RD_0LE0RG_1RG1LF_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LD_0RE0LG_1LG1RF_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6568_12 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RD_0LE0RG_1RG1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LD_0RE0LG_1LG1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6568_13 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RD_0LE1LB_1RG1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LD_0RE1RB_1LG1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6568_14 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD0RD_0LE1LG_1RB1LF_0LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
