(* SBC7_10700.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10700) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10700_00 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LE0LD_0LC0LC_1RF0LA_0LF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_1RE0RD_0RC0RC_1LF0RA_0RF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10700_01 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LE0LD_0LC0LE_1LA0LA_0LF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_1RE0RD_0RC0RE_1RA0RA_0RF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10700_02 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LE0LD_0LC0LE_1RF0LA_0LF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_1RE0RD_0RC0RE_1LF0RA_0RF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10700_03 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LE0LD_0LC0RA_1RB0LA_0LF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_1RE0RD_0RC0LA_1LB0RA_0RF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10700_04 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LE0LD_0LC0RA_1RF0LA_0LF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_1RE0RD_0RC0LA_1LF0RA_0RF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10700_05 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LE0LD_0LC0RE_1RB0LA_0LF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_1RE0RD_0RC0LE_1LB0RA_0RF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10700_06 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LG1LD_1LE0LF_1LA0LC_0RD0RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_1RG1RD_1RE0RF_1RA0RC_0LD0LB_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10700_07 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LG1LD_1LE0RC_1LA0LC_0RD0RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_1RG1RD_1RE0LC_1RA0RC_0LD0LB_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10700_08 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LG1LD_1LE1LE_1LA0LC_0RD0RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_1RG1RD_1RE1RE_1RA0RC_0LD0LB_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10700_09 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RE0LD_0LC1LC_1RB1LE_1RG0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10700_10 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RE1LD_0LB0LG_0LA0RA_0RE0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10700_11 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RE1LD_0LB0LG_0LA0RA_0RE0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10700_12 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RE1LD_0LB0LG_0LC0RA_0RE0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10700_13 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RE1LD_0LB0LG_0LC0RA_0RE0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10700_14 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RE1LD_0LB0LG_0LE0RA_0RE0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
