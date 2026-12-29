(* SBC7_1130.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1130) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=1 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1130_00 : ~halts (TM_from_str "1RB0LA_1LC0LC_1RD1LC_1RF1RE_0RB0RD_1RG1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 1%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110101 d1=001101 d1a=- *)
Lemma sbc7_1130_01 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LA0LB_1RE0RE_0RE1RF_0RA1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_1RA0RB_1LE0LE_0LE1LF_0LA1LG_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1130_02 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LD0RD_0LE0RE_1RF1LG_0RC0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_1RD0LD_0RE0LE_1LF1RG_0LC0RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1130_03 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LG0RD_0LF1RE_1RF0RA_1LB1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_1RG0LD_0RF1LE_1LF0LA_1RB1RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1130_04 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LG0RD_0LF1RE_1RF0RA_1LB1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_1RG0LD_0RF1LE_1LF0LA_1RB1RF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1130_05 : ~halts (TM_from_str "1RB0LA_1LC0LD_1RD0LB_1LG0RE_1RF1RA_0RD0RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1130_06 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0RD_1RF0LC_0RD1RE_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1130_07 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0RD_1RF0LC_0RF1RE_1RC0LG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1130_08 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0RD_1RF0LC_1LF0RE_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1130_09 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0RD_1RG0LC_0RC0RF_1LG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1130_10 : ~halts (TM_from_str "1RB0LA_1LC0LF_---0LD_1RE0LA_1RB1LF_---0RG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1130_11 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RA0LD_0LE0RE_1RC0LA_1RE0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1130_12 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RA0LD_0LE0RE_1RC0LA_1RG0RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1130_13 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RE0LD_1RE0LA_1RB0LG_1RD0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1130_14 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RA0RD_0RE1RD_1LE1LB_1LB1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RF_1LA0LD_0LE1LD_1RE1RB_1RB1RG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.
