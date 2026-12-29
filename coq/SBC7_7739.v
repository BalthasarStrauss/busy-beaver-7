(* SBC7_7739.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7739) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7739_00 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0LG_0LB0LC_0LF1RE_1LD0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0RG_0RB0RC_0RF1LE_1RD0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7739_01 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0LG_0LB0LC_0LF1RE_1RE0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0RG_0RB0RC_0RF1LE_1LE0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7739_02 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0LG_0LE0LC_0LF1RE_0RB0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0RG_0RE0RC_0RF1LE_0LB0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7739_03 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0LG_0RB0LC_0LF1RE_0LD0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0RG_0LB0RC_0RF1LE_0RD0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7739_04 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0LG_0RB0LC_0LF1RE_1LA0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0RG_0LB0RC_0RF1LE_1RA0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7739_05 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0LG_1RE1LE_0LC0RF_1RB1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0RG_1LE1RE_0RC0LF_1LB1LE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7739_06 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0LG_1RE1LE_0LC0RF_1RB1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0RG_1LE1RE_0RC0LF_1LB1LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7739_07 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RA_0LB0LF_0LC1RE_0RD0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LA_0RB0RF_0RC1LE_0LD0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7739_08 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RA_0LB0LF_0LC1RE_0RD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LA_0RB0RF_0RC1LE_0LD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7739_09 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RA_0LB0LF_0LC1RE_1LA0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LA_0RB0RF_0RC1LE_1RA0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7739_10 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RA_0LB0LF_0LC1RE_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LA_0RB0RF_0RC1LE_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7739_11 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RA_0LB0LF_0LC1RE_1LD0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LA_0RB0RF_0RC1LE_1RD0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7739_12 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RA_0LB0LF_0LC1RE_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LA_0RB0RF_0RC1LE_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7739_13 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RA_0LB0LF_0LC1RE_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LA_0RB0RF_0RC1LE_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7739_14 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RE_0RC1LC_1LF1RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LE_0LC1RC_1RF1LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
