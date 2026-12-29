(* SBC7_7285.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7285) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7285_00 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1LE_1LE1LG_1RF0LC_1RD0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1RE_1RE1RG_1LF0RC_1LD0LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7285_01 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_0LF0LF_1LG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_0RF0RF_1RG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7285_02 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_0LF0LF_1LG1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_0RF0RF_1RG1RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7285_03 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_0LF0LF_1LG1LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_0RF0RF_1RG1RC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7285_04 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_0LF0LF_1LG1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_0RF0RF_1RG1RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7285_05 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_0LF0LF_1LG1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_0RF0RF_1RG1RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7285_06 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_0LF0RD_1LG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_0RF0LD_1RG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7285_07 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_0LF0RD_1LG1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_0RF0LD_1RG1RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7285_08 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_0LF0RD_1LG1LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_0RF0LD_1RG1RC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7285_09 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_0LF0RD_1LG1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_0RF0LD_1RG1RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7285_10 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_0LF0RD_1LG1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_0RF0LD_1RG1RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7285_11 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_1RB0LF_1LG1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_1LB0RF_1RG1RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7285_12 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_1RD0LF_1LG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_1LD0RF_1RG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7285_13 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_1RD0LF_1LG1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_1LD0RF_1RG1RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7285_14 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_1RD0LF_1LG1LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_1LD0RF_1RG1RC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
