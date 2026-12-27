(* BEC7_1262.v — 3 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1262) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1262_00 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RC_0RA0LE_---1LF_1RA1LF_1LG0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1262_01 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0RE_0LB---_1LF0LE_1RG1LE_1RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E G A [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1262_02 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD0RF_0LD1LE_---0LA_1LA1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_0LD0LF_0RD1RE_---0RA_1RA1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
