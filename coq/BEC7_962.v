(* BEC7_962.v — 3 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 962) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_962_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_962_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1LF_1LE1RD_0RC0LE_0RA1RB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1RF_1RE1LD_0LC0RE_0LA1LB_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_962_02 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0RD_1LE0LD_1RF1LD_1RA0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
