(* BEC7_554.v — 1 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 554) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_554_00 : ~halts (TM_from_str "1RB1RG_1RC1RG_1RD1RC_1LE0RC_1RA0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LG_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
