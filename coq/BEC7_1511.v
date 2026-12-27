(* BEC7_1511.v — 3 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1511) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1511_00 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_1LE1RD_0RC0LE_0LE0RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_1RE1LD_0LC0RE_0RE0LG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1511_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RB_0RE0LD_1LF1RA_1LD1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1LB_0LE0RD_1RF1LA_1RD1RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1511_02 : ~halts (TM_from_str "1RB1RG_1RC1LB_0LD0RC_1LF1LE_1RG0LD_0LE---_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
