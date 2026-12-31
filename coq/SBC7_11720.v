(* SBC7_11720.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11720) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_11720_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LD1LC_1RE1LG_0RF---_0RA0LF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0RD1RC_1LE1RG_0LF---_0LA0RF_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_11720_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE1RD_0RB0RB_1RD1LF_0LD1RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_11720_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RA0LD_1LA---_0LB1LF_1RA0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LA0RD_1RA---_0RB1RF_1LA0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_11720_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RA0LD_1LA---_0LB1LF_1RF0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LA0RD_1RA---_0RB1RF_1LF0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_11720_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RB0LD_1LA---_0LB1LF_1RA0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LB0RD_1RA---_0RB1RF_1LA0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_11720_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RB0LD_1LA---_0LB1LF_1RF0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LB0RD_1RA---_0RB1RF_1LF0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_11720_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RB0LD_1LA0RF_1RE1LF_---0LG_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LB0RD_1RA0LF_1LE1RF_---0RG_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11720_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RD1LB_1LE1LD_1RB0LF_0LG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LD1RB_1RE1RD_1LB0RF_0RG0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11720_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RD1LB_1LE1LD_1RB0LF_0LG0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LD1RB_1RE1RD_1LB0RF_0RG0LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11720_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE0LD_1LA1RF_1LD1LF_---0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LE0RD_1RA1LF_1RD1RF_---0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11720_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RF0LD_1LA---_0LB1LF_1LD0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LF0RD_1RA---_0RB1RF_1RD0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11720_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RF0LD_1LA---_0LB1LF_1LD0LG_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LF0RD_1RA---_0RB1RF_1RD0RG_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11720_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RF0LD_1LA---_0LB1LF_1LD0LG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LF0RD_1RA---_0RB1RF_1RD0RG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11720_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RF0LD_1LA---_0LG1LF_1LD0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LF0RD_1RA---_0RG1RF_1RD0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11720_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RF0LD_1LA---_1RE1LF_1LD0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LF0RD_1RA---_1LE1RF_1RD0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
