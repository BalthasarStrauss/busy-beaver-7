(* SBC7_1620.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1620) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1620_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RC_1RG0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LC_1LG0RA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1620_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RC_1RG0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LC_1LG0RC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1620_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RC_1RG0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LC_1LG0RF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1620_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RF_1RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LF_1LB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1620_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RF_1RB0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LF_1LB0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1620_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RF_1RB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LF_1LB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1620_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RF_1RB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LF_1LB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1620_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RG1RF_1RB---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LG1LF_1LB---_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1620_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RG1RF_1RB---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LG1LF_1LB---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1620_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RG1RF_1RB---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LG1LF_1LB---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1620_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RG1RF_1RB---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LG1LF_1LB---_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1620_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RC0LD_1LC1LA_1RF---_0RG0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_1620_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RC0LD_1LC1LA_1RF---_0RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1620_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RC0LD_1LC1LA_1RF---_1LF0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_1620_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RC0LD_1LC1LE_1RF0LB_0RD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.
