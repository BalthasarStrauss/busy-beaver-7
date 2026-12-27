(* BEC7_483.v — 5 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 483) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_483_00 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RD_1RA0RE_1LF1RE_1LD0LF_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LD_1LA0LE_1RF1LE_1RD0RF_0LC0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_483_01 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LD_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_483_02 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RC_0LD0LE_0RA0LF_1LE1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD0LC_0RD0RE_0LA0RF_1RE1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_483_03 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD0RF_0RF1LE_1RC0LE_1RA---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD0LF_0LF1RE_1LC0RE_1LA---_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_483_04 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1RB0LE_1LA1LC_1RC1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1LB0RE_1RA1RC_1LC1LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
