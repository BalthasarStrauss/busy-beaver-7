(* SBC7_7287.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7287) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7287_00 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LD_0LF0LF_1LG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RD_0RF0RF_1RG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7287_01 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LD_0LF0LF_1LG1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RD_0RF0RF_1RG1RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7287_02 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LD_0LF0LF_1LG1LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RD_0RF0RF_1RG1RC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7287_03 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LD_0LF0LF_1LG1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RD_0RF0RF_1RG1RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7287_04 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LD_0LF0LF_1LG1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RD_0RF0RF_1RG1RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7287_05 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LD_1RB0LF_1LG1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RD_1LB0RF_1RG1RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7287_06 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_0LF0LF_1LB1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_0RF0RF_1RB1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7287_07 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_0LF0LF_1RA1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_0RF0RF_1LA1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7287_08 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_0LF0LF_1RB1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_0RF0RF_1LB1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7287_09 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_0LF0LF_1RF1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_0RF0RF_1LF1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7287_10 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_1RB0LF_1LC1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_1LB0RF_1RC1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_7287_11 : ~halts (TM_from_str "1RB1LB_0RC0RD_0LD---_1RE0RE_1RF0LG_1LE1RA_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LD_0RD---_1LE0LE_1LF0RG_1RE1LA_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7287_12 : ~halts (TM_from_str "1RB1LB_0RC0RD_1LA---_0RE1RB_1LE1LF_0LG0LF_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LD_1RA---_0LE1LB_1RE1RF_0RG0RF_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7287_13 : ~halts (TM_from_str "1RB1LB_0RC0RD_1LA---_0RE1RB_1LE1LF_0LG0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LD_1RA---_0LE1LB_1RE1RF_0RG0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7287_14 : ~halts (TM_from_str "1RB1LB_0RC0RD_1LA---_0RE1RB_1LE1LF_0LG0RE_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LD_1RA---_0LE1LB_1RE1RF_0RG0LE_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
