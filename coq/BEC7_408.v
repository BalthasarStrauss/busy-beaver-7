(* BEC7_408.v — 2 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 408) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_408_00 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD1LC_1RA1RB_---0LF_0LC1LB_1LD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_408_01 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD0RB_1LE1RD_1LF0LE_0RA0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1LD0LB_1RE1LD_1RF0RE_0LA0RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
