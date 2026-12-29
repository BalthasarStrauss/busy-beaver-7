(* SBC7_7507.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7507) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7507_00 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0LE0RG_1LF1LF_0LA---_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0RE0LG_1RF1RF_0RA---_0LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7507_01 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0LE0RG_1LF1LF_0LA---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0RE0LG_1RF1RF_0RA---_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7507_02 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0LE0RG_1LF1LF_0LA---_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0RE0LG_1RF1RF_0RA---_1LB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7507_03 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0LE0RG_1RB1LF_0LB0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0RE0LG_1LB1RF_0RB0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7507_04 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0LE0RG_1RB1LF_0LB0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0RE0LG_1LB1RF_0RB0LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7507_05 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0LE0RG_1RB1LF_0LB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0RE0LG_1LB1RF_0RB0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7507_06 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0LE0RG_1RD1LF_0LA---_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0RE0LG_1LD1RF_0RA---_0LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7507_07 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0LE0RG_1RD1LF_0LA---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0RE0LG_1LD1RF_0RA---_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7507_08 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0LE0RG_1RD1LF_0LA---_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0RE0LG_1LD1RF_0RA---_1LB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7507_09 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0LE1LG_1RB1LF_0LB0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0RE1RG_1LB1RF_0RB0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7507_10 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0LE1RG_1RB1LF_0LB0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0RE1LG_1LB1RF_0RB0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7507_11 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0RE0RG_0LF1LF_0LA---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0LE0LG_0RF1RF_0RA---_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7507_12 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0RE0RG_0LF1LF_0LA---_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0LE0LG_0RF1RF_0RA---_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7507_13 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0RE0RG_0LF1LF_0LA---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0LE0LG_0RF1RF_0RA---_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7507_14 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1RB_0RE0RG_0LF1LF_0LA---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1LB_0LE0LG_0RF1RF_0RA---_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
