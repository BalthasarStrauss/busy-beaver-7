(* BEC7_2128.v — 7 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2128) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2128_00 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LB_1RA1LE_---0RE_------") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2128_01 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_---0RA_1RD1RA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_1LD1LA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2128_02 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RE0LD_1LC0LD_0RA1RE_1RA---_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0LE0RD_1RC0RD_0LA1LE_1LA---_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2128_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RF_---0LF_1RC1LF_------") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2128_04 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_0RE1RD_1LF1RE_0LA0LF_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_0LE1LD_1RF1LE_0RA0RF_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2128_05 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1LC_1LB1LE_0RC1RB_------") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2128_06 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_0LA---_------") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
