(* SBC7_4037.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4037) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4037_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1LD1RG_1LC0RA_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1RD1LG_1RC0LA_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4037_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1LD1RG_1LC0RA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1RD1LG_1RC0LA_0RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4037_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1LD1RG_1LC0RA_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1RD1LG_1RC0LA_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4037_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1LD1RG_1LC1LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1RD1LG_1RC1RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4037_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1RB0RA_0LG0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1LB0LA_0RG0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4037_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1RB0RA_0LG0RA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1LB0LA_0RG0LA_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4037_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1RB0RA_0LG0RE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1LB0LA_0RG0LE_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4037_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1RB0RA_0LG0RE_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1LB0LA_0RG0LE_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4037_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1RB0RA_0LG1LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1LB0LA_0RG1RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4037_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1RB0RA_0LG1LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1LB0LA_0RG1RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4037_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1RB0RE_0LG0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1LB0LE_0RG0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4037_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1RB0RE_0LG0RA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1LB0LE_0RG0LA_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4037_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1RB0RE_0LG0RE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1LB0LE_0RG0LE_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4037_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1RB0RE_0LG0RE_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1LB0LE_0RG0LE_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4037_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1RB0RE_0LG1LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1LB0LE_0RG1RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
