(* SBC7_11217.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11217) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11217_00 : ~halts (TM_from_str "1RB1RD_0LC0LE_1LG0RD_1RE0RD_0LF0RA_1LB1LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RE_1RG0LD_1LE0LD_0RF0LA_1RB1RF_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11217_01 : ~halts (TM_from_str "1RB1RD_0LC0LE_1LG0RD_1RE1RB_0LF0RA_1LB1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RE_1RG0LD_1LE1LB_0RF0LA_1RB1RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11217_02 : ~halts (TM_from_str "1RB1RD_0LC0LE_1LG0RD_1RE1RB_0LF0RA_1LB1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RE_1RG0LD_1LE1LB_0RF0LA_1RB1RF_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11217_03 : ~halts (TM_from_str "1RB1RD_0LC0LE_1LG0RD_1RE1RB_0LF0RA_1LB1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RE_1RG0LD_1LE1LB_0RF0LA_1RB1RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11217_04 : ~halts (TM_from_str "1RB1RD_0LC0LE_1LG0RD_1RE1RB_0LF0RA_1LB1LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RE_1RG0LD_1LE1LB_0RF0LA_1RB1RF_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11217_05 : ~halts (TM_from_str "1RB1RD_0LC0LE_1RD0RB_1RE---_1LF0RA_1LG1LC_1RG1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_11217_06 : ~halts (TM_from_str "1RB1RD_0LC0LE_1RD0RC_1LB0RE_1RC1LF_0RF0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_11217_07 : ~halts (TM_from_str "1RB1RD_0LC0LE_1RE1LD_1RE0LB_0RG1LF_---0LB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_11217_08 : ~halts (TM_from_str "1RB1RD_0LC0LE_1RE1LD_1RE0LB_0RG1LF_---1RC_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_11217_09 : ~halts (TM_from_str "1RB1RD_0LC0LE_1RE1LD_1RE0RC_0RG1LF_---0LB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_11217_10 : ~halts (TM_from_str "1RB1RD_0LC0LE_1RE1LD_1RE1RE_0RG1LF_---0LB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_11217_11 : ~halts (TM_from_str "1RB1RD_0LC0LE_1RF0LD_1LE0RA_1LB0RG_0RD---_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RE_1LF0RD_1RE0LA_1RB0LG_0LD---_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101011 d1=011011 d1a=01 *)
Lemma sbc7_11217_12 : ~halts (TM_from_str "1RB1RD_0LC0LE_1RF1LD_0RE0LB_1RG0LB_1RA---_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11217_13 : ~halts (TM_from_str "1RB1RD_0LC0LF_0LG0RD_1RE0RD_1LB1LA_1LE0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RF_0RG0LD_1LE0LD_1RB1RA_1RE0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11217_14 : ~halts (TM_from_str "1RB1RD_0LC0LF_1LG0RD_1RE0RD_1LB1LA_1LE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RF_1RG0LD_1LE0LD_1RB1RA_1RE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
