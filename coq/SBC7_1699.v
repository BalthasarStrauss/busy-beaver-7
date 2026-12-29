(* SBC7_1699.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1699) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1699_00 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD0LF_0LE1LB_1RF0LG_1LA0RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD0RF_0RE1RB_1LF0RG_1RA0LB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1699_01 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD0LF_0LE1RC_1RF0LG_1LA0RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD0RF_0RE1LC_1LF0RG_1RA0LB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1699_02 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD1LF_0LE1RC_1RF0LG_1LA0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD1RF_0RE1LC_1LF0RG_1RA0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1699_03 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LB0RE_0RE1RA_1RF0LC_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1699_04 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LB0RE_0RE1RA_1RF0LC_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_1699_05 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LB0RF_---0LE_0LC1LA_1RB1RG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_1RB0LF_---0RE_0RC1RA_1LB1LG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1699_06 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LB0RF_0RE1RA_0RC0LC_1RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=010110 d1a=01011 *)
Lemma sbc7_1699_07 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LB0RF_1LG0LE_0LC1LA_1RB1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_1RB0LF_1RG0RE_0RC1RA_1LB1LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=010110 d1a=01011 *)
Lemma sbc7_1699_08 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LB0RF_1LG0LE_0LC1LA_1RB1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_1RB0LF_1RG0RE_0RC1RA_1LB1LA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1699_09 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD---_1RG0LE_0RG1RF_1RA0RE_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1699_10 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD0LE_0LA0RB_0LA0RF_1RG---_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1699_11 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD0LE_0LA0RB_0LA0RF_1RG---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1699_12 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD0LE_0LA0RB_0LG0RF_1RG---_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1699_13 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD0LE_0LA0RB_0RC0RF_1RG---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1699_14 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD0LE_0LA0RB_1RC0RF_1RG---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
