(* SBC7_2907.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2907) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_2907_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_1LG0RA_0RF1RF_1LC0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_1RG0LA_0LF1LF_1RC0RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_2907_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_1LG0RA_0RF1RF_1LC0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_1RG0LA_0LF1LF_1RC0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_2907_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_1LG0RA_0RF1RF_1LC0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_1RG0LA_0LF1LF_1RC0RD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2907_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LF0RA_0RB1RG_0RC---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RG_1RF0LA_0LB1LG_0LC---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2907_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LF0RA_0RB1RG_1LC---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RG_1RF0LA_0LB1LG_1RC---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_2907_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LF0RA_0RF1RG_1LC---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RG_1RF0LA_0LF1LG_1RC---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_2907_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LG0RA_0RF0LE_1RG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RG_1RG0LA_0LF0RE_1LG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_2907_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LG0RA_0RF1RG_1LC---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RG_1RG0LA_0LF1LG_1RC---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2907_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LG0RA_0RF1RG_1RC---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RG_1RG0LA_0LF1LG_1LC---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2907_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LG0RA_0RF1RG_1RD---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RG_1RG0LA_0LF1LG_1LD---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_2907_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LG0RA_0RF1RG_1RG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RG_1RG0LA_0LF1LG_1LG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_2907_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LG0RA_1RF1RG_0RD---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RG_1RG0LA_1LF1LG_0LD---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_2907_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LG0RA_1RF1RG_1LB---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RG_1RG0LA_1LF1LG_1RB---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1 *)
Lemma sbc7_2907_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LF0LC_1RB1RG_1LB0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2907_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LG1LA_0LA---_0RB0LD_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
