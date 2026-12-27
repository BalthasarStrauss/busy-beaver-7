(* BEC7_1641.v — 3 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1641) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1641_00 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD1LA_0LE1LC_1RB1LF_0LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1641_01 : ~halts (TM_from_str "1RB1RG_1RC0RE_0RD1LF_1LA1RD_1LB---_0LF0LB_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LE_0LD1RF_1RA1LD_1RB---_0RF0RB_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1641_02 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_0RF0LE_0LD1LC_1RC1LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_0LF0RE_0RD1RC_1LC1RA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
