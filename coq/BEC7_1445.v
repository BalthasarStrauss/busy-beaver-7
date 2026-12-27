(* BEC7_1445.v — 5 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1445) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1445_00 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RD_0RE0LC_1LF0RA_1LD1LA_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0RD1LD_0LE0RC_1RF0LA_1RD1RA_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G C D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1445_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RB_0RE0LD_1LC1RE_1RA1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1LB_0LE0RD_1RC1LE_1LA1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1445_02 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0LA_1LD0LE_0LD1RF_1LC---_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD0RA_1RD0RE_0RD1LF_1RC---_0LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_1445_03 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD1RE_1LB0LD_1RA0RC_1LB0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD1LE_1RB0RD_1LA0LC_1RB0RA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1445_04 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1RC_0LE0LD_1RF1LD_0RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1LC_0RE0RD_1LF1RD_0LA0RD_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
