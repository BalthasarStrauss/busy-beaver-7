(* BEC7_2152.v — 2 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2152) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2152_00 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LC_0RD1RE_0RA1LC_1RA---_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RC_0LD1LE_0LA1RC_1LA---_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2152_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LF1LA_1RE0RD_0LE1LC_0LA---_------") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.
