(* SBC7_7178.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7178) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7178_00 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RG_0RE0RB_1LA0RC_---0LA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7178_01 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RG_1RE0LA_0LF0RC_---0LA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7178_02 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RG_1RE0LA_1LF0RC_---0LA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7178_03 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RG_1RE0LD_0LF0RC_---0LA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7178_04 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RG_1RE1RE_0LF0RC_---0LA_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7178_05 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RG_1RE1RF_1LD0RC_---0LA_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7178_06 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RG_1RE1RF_1LD0RC_---0LA_0LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7178_07 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RG_1RE1RF_1LD0RC_---0LA_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7178_08 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RG_1RE1RF_1LD0RC_---0LA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7178_09 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RG_1RE1RF_1LD0RC_---0LA_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7178_10 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RG_1RE1RF_1LD0RC_---0LA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7178_11 : ~halts (TM_from_str "1RB1LA_1RC1LG_1LD1RE_1LF0RC_1RF0RD_1RD1RG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7178_12 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD1RE_1LC0RB_0RC0RF_1LA0RC_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7178_13 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RC_1LE0LA_0LD0LF_0RG1LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD0LC_1RE0RA_0RD0RF_0LG1RF_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7178_14 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RC_1LG0LE_1RF1LE_---0RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD0LC_1RG0RE_1LF1RE_---0LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.
