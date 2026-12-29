(* SBC7_7005.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7005) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7005_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LB0RD_0LE---_0LF0RB_1LG0RA_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7005_01 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LB0RD_0LE---_0LF0RB_1LG0RA_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7005_02 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RD_0LA0RB_0LE1LF_---0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD0LD_0RA0LB_0RE1RF_---0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7005_03 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RD_0LA0RB_0LF0LG_---1LE_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD0LD_0RA0LB_0RF0RG_---1RE_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7005_04 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RE_0LA0LG_1RF1RF_1RC0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7005_05 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1LA_0LB1LF_0RF0RB_1RA0LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7005_06 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1LG_0LB---_1RF0RB_1RA0LC_0LF1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7005_07 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1LG_0LB1LF_0RF0RB_1RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7005_08 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1LG_0LB1LF_0RF0RB_1RA0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7005_09 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1RC_0LA1LD_0RF0RB_0LG1RF_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7005_10 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1RC_0LA1LD_0RF0RB_1LG1RF_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 1%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7005_11 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LD_1LC1LA_0LF0RB_0RC0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7005_12 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LE_1LC1RF_1LD1RG_---0RB_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7005_13 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LE_1LC1RF_1LD1RG_---0RB_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7005_14 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LE_1LC1RF_1LD1RG_---0RB_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.
