(* SBC7_7168.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7168) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_7168_00 : ~halts (TM_from_str "1RB1LA_1RC1LC_1LD0RF_0LA0LE_---1LF_1LG1RB_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RC_1RD0LF_0RA0RE_---1RF_1RG1LB_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7168_01 : ~halts (TM_from_str "1RB1LA_1RC1LC_1LD1RF_1RA0LE_---1LD_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7168_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LB1RE_---0LA_1RF0RG_1RG1RB_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7168_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LB1RE_---0LA_1RF0RG_1RG1RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7168_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LB1RE_1RB0LA_0RF0RG_1RD1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7168_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LB1RE_1RD0LA_0RF0RG_0RB1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7168_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_---0LA_1RF0RG_1RG0RA_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7168_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_0RA0LA_0RF0RG_1RD1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7168_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_0RD0LA_0RF0RG_0RB1RE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7168_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_0RD0LA_0RF0RG_0RB1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7168_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_0RF0LA_0RC0RG_0RB0LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7168_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_0RF0LA_0RC0RG_0RB0LC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7168_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_0RF0LA_0RC0RG_0RB0LF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7168_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_0RF0LA_0RC0RG_0RB1RC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7168_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_0RF0LA_0RC0RG_1LA---_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
