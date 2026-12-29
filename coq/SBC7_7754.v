(* SBC7_7754.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7754) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7754_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_1RG0LB_1RF0LC_0RA0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7754_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD---_1LB0LC_1LF0RE_1LG0RA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD---_1RB0RC_1RF0LE_1RG0LA_0RF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7754_02 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD---_1LB0LC_1LF0RE_1LG0RA_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD---_1RB0RC_1RF0LE_1RG0LA_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7754_03 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD---_1LB0LC_1LF0RE_1LG0RA_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD---_1RB0RC_1RF0LE_1RG0LA_0RF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=- *)
Lemma sbc7_7754_04 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD---_1LB0LC_1LG0RF_0LG0RE_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD---_1RB0RC_1RG0LF_0RG0LE_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7754_05 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LB_1RB1LD_0RF0RB_1RG0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7754_06 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LB_1RB1LD_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7754_07 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LB_1RB1LD_0RF0RB_1RG0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7754_08 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LB_1RB1LD_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7754_09 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LF_0LB0LC_1LF1RE_---0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RF_0RB0RC_1RF1LE_---0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7754_10 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LF_1RB1LD_1RA0RB_---1RG_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7754_11 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LF_1RB1LD_1RA0RB_0RG1RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7754_12 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LG_0LB0LC_0LF1RE_---0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RG_0RB0RC_0RF1LE_---0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7754_13 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LG_0LB0LC_0LF1RE_0LC0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RG_0RB0RC_0RF1LE_0RC0LA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7754_14 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LG_0LB0LC_0LF1RE_0RA0RE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RG_0RB0RC_0RF1LE_0LA0LE_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
