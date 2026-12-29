(* SBC7_7755.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7755) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LG_0LB0LC_0LF1RE_1LD0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RG_0RB0RC_0RF1LE_1RD0LA_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LG_0LB0LC_0LF1RE_1RB0RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RG_0RB0RC_0RF1LE_1LB0LF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_02 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LG_0LE0LC_0LF1RE_0RB0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RG_0RE0RC_0RF1LE_0LB0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_03 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RA_0LB0LF_0LC1RE_0RD0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LA_0RB0RF_0RC1LE_0LD0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_04 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RA_0LB0LF_0LC1RE_0RD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LA_0RB0RF_0RC1LE_0LD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_05 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RA_0LB0LF_0LC1RE_0RE0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LA_0RB0RF_0RC1LE_0LE0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_06 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RA_0LB0LF_0LC1RE_0RE0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LA_0RB0RF_0RC1LE_0LE0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_07 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RA_0LB0LF_0LC1RE_0RE1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LA_0RB0RF_0RC1LE_0LE1RG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_08 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RA_0LB0LF_0LC1RE_1LA0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LA_0RB0RF_0RC1LE_1RA0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_09 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RA_0LB0LF_0LC1RE_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LA_0RB0RF_0RC1LE_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_10 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RA_0LB0LF_0LC1RE_1LC0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LA_0RB0RF_0RC1LE_1RC0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_11 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RA_0LB0LF_0LC1RE_1LD0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LA_0RB0RF_0RC1LE_1RD0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_12 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RA_0LB0LF_0LC1RE_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LA_0RB0RF_0RC1LE_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_13 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RE_0LB0LC_0LF1RE_0LG0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LE_0RB0RC_0RF1LE_0RG0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7755_14 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RE_0LB0LC_0LF1RE_1LG0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LE_0RB0RC_0RF1LE_1RG0LA_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.
