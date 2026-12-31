(* SBC7_10140.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10140) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10140_00 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE---_1LF0RF_0LA1LD_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE---_1RF0LF_0RA1RD_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10140_01 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE---_1LF0RF_0LA1RB_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE---_1RF0LF_0RA1LB_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10140_02 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE---_1LF0RF_0LA1RD_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE---_1RF0LF_0RA1LD_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10140_03 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE---_1LF0RF_0LA1RD_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE---_1RF0LF_0RA1LD_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10140_04 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE---_1LF1LA_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE---_1RF1RA_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10140_05 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE---_1LF1RB_0LA0RA_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE---_1RF1LB_0RA0LA_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10140_06 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE---_1LF1RB_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE---_1RF1LB_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10140_07 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE1LG_1LF1RD_0LA---_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE1RG_1RF1LD_0RA---_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10140_08 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE1LG_1LF1RD_0LA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE1RG_1RF1LD_0RA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10140_09 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE1LG_1LF1RD_0LA---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE1RG_1RF1LD_0RA---_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10140_10 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE1RF_1LF1RD_0LA---_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE1LF_1RF1LD_0RA---_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10140_11 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE1RF_1LF1RD_0LA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE1LF_1RF1LD_0RA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10140_12 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RE0RD_1RC0LG_0LF1LB_1LA1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LE0LD_1LC0RG_0RF1RB_1RA1RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10140_13 : ~halts (TM_from_str "1RB1LG_0LC0LF_1LA0RD_1RE0LC_1RF1RB_1LF1LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_1RA0LD_1LE0RC_1LF1LB_1RF1RD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10140_14 : ~halts (TM_from_str "1RB1LG_0LC0LF_1LE1RD_0RE0LB_1LF0RF_0LA0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_1RE1LD_0LE0RB_1RF0LF_0RA0LF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
