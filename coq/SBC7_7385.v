(* SBC7_7385.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7385) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7385_00 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RA_1LF1RE_1RC1LC_0LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LA_1RF1LE_1LC1RC_0RB0RF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7385_01 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RA_1LF1RE_1RC1RB_0LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LA_1RF1LE_1LC1LB_0RB0RF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7385_02 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RA_1LG1RE_1RF0RB_0RD---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LA_1RG1LE_1LF0LB_0LD---_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7385_03 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RD_1LF1RE_1RC0RB_0LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LD_1RF1LE_1LC0LB_0RB0RF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7385_04 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RD_1LF1RE_1RC0RB_1LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LD_1RF1LE_1LC0LB_1RB0RF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7385_05 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RD_1LF1RE_1RC1LC_0LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LD_1RF1LE_1LC1RC_0RB0RF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7385_06 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RD_1LF1RE_1RC1LC_1LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LD_1RF1LE_1LC1RC_1RB0RF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7385_07 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RD_1LF1RE_1RC1RB_0LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LD_1RF1LE_1LC1LB_0RB0RF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7385_08 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RD_1LF1RE_1RC1RB_1LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LD_1RF1LE_1LC1LB_1RB0RF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7385_09 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RD_1LG1RE_1RF0RB_0RD---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LD_1RG1LE_1LF0LB_0LD---_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7385_10 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RE_1LF1RE_1RC1LC_0LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LE_1RF1LE_1LC1RC_0RB0RF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7385_11 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RE_1LF1RE_1RC1RB_0LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LE_1RF1LE_1LC1LB_0RB0RF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7385_12 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD0LB_0RE1RF_1LB1RD_0RC0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD0RB_0LE1LF_1RB1LD_0LC0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7385_13 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD0RC_1RE0LF_1LA1RC_1LE1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD0LC_1LE0RF_1RA1LC_1RE1RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7385_14 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD0RD_0LE1RF_1RF1LB_0RC0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD0LD_0RE1LF_1LF1RB_0LC0LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
