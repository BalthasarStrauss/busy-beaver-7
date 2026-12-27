(* BEC7_1371.v — 2 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1371) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1371_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RB_1RE0LD_1LF0LB_1RA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1LB_1LE0RD_1RF0RB_1LA1RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1371_01 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_0RF1LE_1RC0LE_1RA0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_0LF1RE_1LC0RE_1LA0RD_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
