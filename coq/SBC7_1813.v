(* SBC7_1813.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1813) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1813_00 : ~halts (TM_from_str "1RB0LC_0LC---_1RF0RD_0RE0LF_1LF1RG_0LG0RA_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_1813_01 : ~halts (TM_from_str "1RB0LC_0LC---_1RF0RD_1RE1LG_0RC0RB_0LG0LD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LF0LD_1LE1RG_0LC0LB_0RG0RD_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1813_02 : ~halts (TM_from_str "1RB0LC_0LC---_1RF1LD_0RE0LE_0RG1LB_0RG0RF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1813_03 : ~halts (TM_from_str "1RB0LC_0LC---_1RF1LD_1RE0LG_0LA0RC_1RA0RG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1813_04 : ~halts (TM_from_str "1RB0LC_0LC---_1RF1LD_1RE0LG_0LA0RC_1RA0RG_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1813_05 : ~halts (TM_from_str "1RB0LC_0LC---_1RF1LD_1RE0LG_1LF0RC_1RA0RG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1813_06 : ~halts (TM_from_str "1RB0LC_0LC---_1RF1LD_1RE0LG_1LF0RC_1RA0RG_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1813_07 : ~halts (TM_from_str "1RB0LC_0LC---_1RF1LD_1RE1LF_0LA0RC_1RA0RG_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1813_08 : ~halts (TM_from_str "1RB0LC_0LC---_1RF1LD_1RE1LF_1LF0RC_1RA0RG_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1813_09 : ~halts (TM_from_str "1RB0LC_0LC---_1RG1LD_0LE1RG_1RF0LB_1LA0RC_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LG1RD_0RE1LG_1LF0RB_1RA0LC_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1813_10 : ~halts (TM_from_str "1RB0LC_0LC---_1RG1LD_0LE1RG_1RF0LB_1LA0RD_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LG1RD_0RE1LG_1LF0RB_1RA0LD_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1813_11 : ~halts (TM_from_str "1RB0LC_0LC0LA_---1LD_1LE1LB_1RF0RF_0RG1RF_1LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RA_---1RD_1RE1RB_1LF0LF_0LG1LF_1RG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1813_12 : ~halts (TM_from_str "1RB0LC_0LC0LA_1LC1LD_1LE1LB_0LF0RG_1RD---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RA_1RC1RD_1RE1RB_0RF0LG_1LD---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1813_13 : ~halts (TM_from_str "1RB0LC_0LC0LA_1LC1LD_1LE1LB_0LF0RG_1RG---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RA_1RC1RD_1RE1RB_0RF0LG_1LG---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1813_14 : ~halts (TM_from_str "1RB0LC_0LC0LA_1LC1LD_1LE1LB_1LF0RG_0RG---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RA_1RC1RD_1RE1RB_1RF0LG_0LG---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.
