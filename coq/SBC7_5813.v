(* SBC7_5813.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5813) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5813_00 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RB_0LE1LG_1RB1LF_0LB1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LB_0RE1RG_1LB1RF_0RB1LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5813_01 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RB_0LE1RE_1LG1LF_0LB---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LB_0RE1LE_1RG1RF_0RB---_1LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5813_02 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RB_0LE1RG_0RG1LF_0LB1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LB_0RE1LG_0LG1RF_0RB1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5813_03 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RB_0LE1RG_0RG1LF_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LB_0RE1LG_0LG1RF_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5813_04 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RB_0LE1RG_0RG1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LB_0RE1LG_0LG1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5813_05 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RB_0LE1RG_1RB1LF_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LB_0RE1LG_1LB1RF_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5813_06 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RB_0LE1RG_1RB1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LB_0RE1LG_1LB1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5813_07 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RE_0LA---_0LF1LG_1LG1RB_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LE_0RA---_0RF1RG_1RG1LB_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5813_08 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_0LA0RG_0LC---_1RB0RE_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5813_09 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_0LA1LB_0LC---_0RG0LB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5813_10 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_0LA1RE_0LC0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5813_11 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_0LA1RF_0LC---_0RG0LB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5813_12 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_0LE1RG_1RB1LC_0RC0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LF_0RE1LG_1LB1RC_0LC0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5813_13 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_0LE1RG_1RF1LC_0RC0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LF_0RE1LG_1LF1RC_0LC0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5813_14 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RC_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LC_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
