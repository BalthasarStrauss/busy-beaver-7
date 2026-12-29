(* SBC7_476.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 476) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_476_00 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB1LF_1RB0RC_1LG0LA_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB1RF_1LB0LC_1RG0RA_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_476_01 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB1LF_1RB0RC_1LG1LA_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB1RF_1LB0LC_1RG1RA_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_476_02 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1LA_1LB0LD_0RB0RG_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LF_1RE1RA_1RB0RD_0LB0LG_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_476_03 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1LA_1LB0LD_0RB0RG_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LF_1RE1RA_1RB0RD_0LB0LG_0LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_476_04 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1LA_1LB0LD_0RB0RG_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LF_1RE1RA_1RB0RD_0LB0LG_1LF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_476_05 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1LA_1LB0LD_0RB0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LF_1RE1RA_1RB0RD_0LB0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_476_06 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1LA_1LB0LD_1LF0RG_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LF_1RE1RA_1RB0RD_1RF0LG_0LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_476_07 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1LA_1LB0LD_1LF0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LF_1RE1RA_1RB0RD_1RF0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_476_08 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1LA_1LB0LD_1RE0RG_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LF_1RE1RA_1RB0RD_1LE0LG_0LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_476_09 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1LA_1LB0LD_1RE0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LF_1RE1RA_1RB0RD_1LE0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_476_10 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RG_0LE0RA_1RB1LF_0LG0RB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LG_0RE0LA_1LB1RF_0RG0LB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_476_11 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RG_0LE0RA_1RB1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LG_0RE0LA_1LB1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_476_12 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RG_0LE0RA_1RG1LF_0LG0RB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LG_0RE0LA_1LG1RF_0RG0LB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_476_13 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RG_0LE0RA_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LG_0RE0LA_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_476_14 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RG_0LE0RE_1RB1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LG_0RE0LE_1LB1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
