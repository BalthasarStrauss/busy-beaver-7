(* BEC7_137.v — 3 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 137) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_137_00 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LC_1LE1LC_0RF---_0RG1RF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RC_1RE1RC_0LF---_0LG1LF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G C C (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_137_01 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_0RG1LE_1RC0LE_---0LD_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_0LG1RE_1LC0RE_---0RD_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_137_02 : ~halts (TM_from_str "1RB1RG_1RC1RC_0RD---_1LD1RE_1LF1RE_0LF1LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LC_0LD---_1RD1LE_1RF1LE_0RF1RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
