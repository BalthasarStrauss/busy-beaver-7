(* SBC7_4607.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4607) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4607_00 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LG_1RB0LF_1LG1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RG_1LB0RF_1RG1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4607_01 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LG_1RB0LF_1LG1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RG_1LB0RF_1RG1RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4607_02 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LG_1RB0LF_1LG1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RG_1LB0RF_1RG1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=010010 d1a=011 *)
Lemma sbc7_4607_03 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_1LE0LD_0LF1LA_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_1RE0RD_0RF1RA_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=0011 *)
Lemma sbc7_4607_04 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_1LE0LD_0LF1LF_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_1RE0RD_0RF1RF_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_4607_05 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_1LE0LD_0LF1RB_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_1RE0RD_0RF1LB_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_4607_06 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_1LE0LD_0LF1RD_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_1RE0RD_0RF1LD_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4607_07 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LG_0LE0LC_1RB0LF_1LC0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RG_0RE0RC_1LB0RF_1RC0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4607_08 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LG_0LE0LC_1RB0LF_1LC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RG_0RE0RC_1LB0RF_1RC0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4607_09 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LG_0LE0LC_1RB0LF_1LC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RG_0RE0RC_1LB0RF_1RC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4607_10 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LG_0LE0LC_1RB0LF_1LC1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RG_0RE0RC_1LB0RF_1RC1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4607_11 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LG_0LE0LC_1RB0LF_1LC1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RG_0RE0RC_1LB0RF_1RC1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4607_12 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LG_0LE0LC_1RG0LF_1LC0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RG_0RE0RC_1LG0RF_1RC0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4607_13 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LG_0LE0LC_1RG0LF_1LC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RG_0RE0RC_1LG0RF_1RC0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4607_14 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LG_0LE0LC_1RG0LF_1LC1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RG_0RE0RC_1LG0RF_1RC1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
