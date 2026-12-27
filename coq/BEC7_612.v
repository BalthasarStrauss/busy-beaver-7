(* BEC7_612.v — 3 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 612) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_612_00 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD1RF_1RF1LE_1RC0LE_1LG---_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD1LF_1LF1RE_1LC0RE_1RG---_0LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_612_01 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1RC_0LE0LD_1LF1LD_0RA1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1LC_0RE0RD_1RF1RD_0LA1LB_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_612_02 : ~halts (TM_from_str "1RB1RG_1RC1RG_1RD1RC_1LE0RC_1RA0LF_0LE1LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LG_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
