(* BEC7_1619.v — 3 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1619) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1619_00 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RC_1RA1RE_1LF0RE_0LF0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD1LC_1LA1LE_1RF0LE_0RF0RD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1619_01 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD1RF_0RF1LE_1RC0LE_1LG---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD1LF_0LF1RE_1LC0RE_1RG---_0LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1619_02 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD1LA_1LF1LC_0RC1RB_0RB0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD1RA_1RF1RC_0LC1LB_0LB0RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
