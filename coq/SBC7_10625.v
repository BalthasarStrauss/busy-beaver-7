(* SBC7_10625.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10625) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10625_00 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10625_01 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RE1LD_0LE0RC_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_1LE1RD_0RE0LC_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10625_02 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RE1LD_0LE0RF_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_1LE1RD_0RE0LF_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10625_03 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RE1LD_0LE1LB_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_1LE1RD_0RE1RB_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10625_04 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RE1LD_1LA0LG_1LF0RC_---0LA_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_1LE1RD_1RA0RG_1RF0LC_---0RA_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10625_05 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RE1LD_1LA0LG_1LF0RC_---0LA_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_1LE1RD_1RA0RG_1RF0LC_---0RA_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10625_06 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RE1LD_1LA0LG_1LF0RC_---0LA_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_1LE1RD_1RA0RG_1RF0LC_---0RA_0RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10625_07 : ~halts (TM_from_str "1RB1RB_0LC1RF_---0LD_1LE1LE_1LA0LB_1LC0RG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---0RD_1RE1RE_1RA0RB_1RC0LG_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10625_08 : ~halts (TM_from_str "1RB1RB_0LC1RF_---0LD_1LE1LE_1LA0LB_1LC0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---0RD_1RE1RE_1RA0RB_1RC0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10625_09 : ~halts (TM_from_str "1RB1RB_0LC1RF_---1LD_0LE0LE_1LA0LB_0RG1LD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---1RD_0RE0RE_1RA0RB_0LG1RD_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10625_10 : ~halts (TM_from_str "1RB1RB_0LC1RF_0RD0LD_1RA1LE_0LD1LE_0RB0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10625_11 : ~halts (TM_from_str "1RB1RB_0LC1RF_0RE0LD_0LE1LD_1RA1LD_0RB0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10625_12 : ~halts (TM_from_str "1RB1RB_0LC1RF_0RE0LD_1LE1LD_1RA1RC_0LE0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10625_13 : ~halts (TM_from_str "1RB1RB_0LC1RF_0RE0LD_1LE1LD_1RA1RC_0RB0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10625_14 : ~halts (TM_from_str "1RB1RB_0LC1RF_0RE0LD_1LE1LD_1RA1RC_0RE0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
