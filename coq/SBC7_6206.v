(* SBC7_6206.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6206) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6206_00 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1LA_0LE---_1RB1LF_0LG1RB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1RA_0RE---_1LB1RF_0RG1LB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6206_01 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1LA_0LE---_1RG1LF_0LG1RB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1RA_0RE---_1LG1RF_0RG1LB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6206_02 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1LA_0LE0RG_1RB1LC_0LD1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1RA_0RE0LG_1LB1RC_0RD1LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6206_03 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1LE_0LE---_1RB1LF_0LG1RB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1RE_0RE---_1LB1RF_0RG1LB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6206_04 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1LE_0LE0RG_1RB1LC_0LD1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1RE_0RE0LG_1LB1RC_0RD1LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6206_05 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1LE_0LE1RF_1RB1LC_---0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1RE_0RE1LF_1LB1RC_---0RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6206_06 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1RB_0LE---_1LB1LF_0LG0RB_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1LB_0RE---_1RB1RF_0RG0LB_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6206_07 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1RB_0LE---_1RB1LF_0LG0RB_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG0LB_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6206_08 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1RB_0LE---_1RB1LF_0LG1LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG1RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6206_09 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1RB_0LE---_1RB1LF_0LG1LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG1RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6206_10 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1RB_0LE---_1RB1LF_0LG1RB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG1LB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6206_11 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1RB_0LE---_1RG1LF_0LG1LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1LB_0RE---_1LG1RF_0RG1RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6206_12 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1RB_0LE0RG_1RB1LC_0LD0RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1LB_0RE0LG_1LB1RC_0RD0LD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6206_13 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1RB_0LE0RG_1RB1LC_0LD1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1LB_0RE0LG_1LB1RC_0RD1RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6206_14 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1RB_0LE0RG_1RB1LC_0LD1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1LB_0RE0LG_1LB1RC_0RD1LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
