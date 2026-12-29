(* SBC7_4345.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4345) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4345_00 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1RC1LF_0LB1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1LC1RF_0RB1RA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4345_01 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1RC1LF_0LB1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1LC1RF_0RB1RE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4345_02 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1RF1LC_0LF1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1LF1RC_0RF1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4345_03 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1RF1LC_0RC---_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1LF1RC_0LC---_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4345_04 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1RF1LC_0RG---_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1LF1RC_0LG---_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4345_05 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1RG1LF_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1LG1RF_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4345_06 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1RG1LF_0LB1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1LG1RF_0RB1RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4345_07 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RE_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4345_08 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RE_1RB1LF_0LB1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4345_09 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RE_1RB1LF_0LB1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1LC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4345_10 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RE_1RB1LF_0LB1RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4345_11 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RF_1RB1LC_1RB1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LF_1LB1RC_1LB1LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4345_12 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LE_0LE0RA_1RB1LF_1LD1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RE_0RE0LA_1LB1RF_1RD1RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4345_13 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LF_0LE0RA_1RB1LC_0RF1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RF_0RE0LA_1LB1RC_0LF1RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4345_14 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LF_0LE0RA_1RB1LC_0RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RF_0RE0LA_1LB1RC_0LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
