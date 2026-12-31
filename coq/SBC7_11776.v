(* SBC7_11776.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11776) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11776_00 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LG0RD_1RA0LE_1LF0LC_1LD1LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RG0LD_1LA0RE_1RF0RC_1RD1RF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11776_01 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LG1LD_0RB0LD_0RF0LF_---0RG_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RG1RD_0LB0RD_0LF0RF_---0LG_1LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11776_02 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LG1LD_0RB1LC_0RF0LF_---0RG_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RG1RD_0LB1RC_0LF0RF_---0LG_1LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11776_03 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB0RC_1LF0LD_0LG1LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB0LC_1RF0RD_0RG1RB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11776_04 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB0RC_1LF0LD_1LG1LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB0LC_1RF0RD_1RG1RB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11776_05 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB0RC_1LF0LD_1LG1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB0LC_1RF0RD_1RG1RB_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11776_06 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB0RC_1LG0LF_---0RC_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB0LC_1RG0RF_---0LC_1LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11776_07 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB0RC_1LG0LF_---0RC_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB0LC_1RG0RF_---0LC_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11776_08 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB0RC_1LG0LF_---0RE_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB0LC_1RG0RF_---0LE_1LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11776_09 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB0RC_1LG1LF_---1RC_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB0LC_1RG1RF_---1LC_1LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11776_10 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB0RC_1LG1LF_---1RC_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB0LC_1RG1RF_---1LC_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11776_11 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB0RE_1LG0LF_---0RC_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB0LE_1RG0RF_---0LC_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11776_12 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB1LG_1LG0LF_---0RC_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB1RG_1RG0RF_---0LC_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11776_13 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB1RA_1LG0LF_---0RC_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB1LA_1RG0RF_---0LC_0LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11776_14 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB1RA_1LG0LF_---0RC_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB1LA_1RG0RF_---0LC_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.
