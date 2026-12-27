(* BEC7_2156.v — 6 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2156) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2156_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LF_---0LF_1RC1LD_------") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2156_01 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD---_0RE1RD_1LF1RE_0LA0LF_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD---_0LE1LD_1RF1LE_0RA0RF_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2156_02 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD---_1RE1RD_1LF0RE_0LF0LA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD---_1LE1LD_1RF0LE_0RF0RA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2156_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0RE_1LE0RD_0LE0LA_---0RC_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD0LE_1RE0LD_0RE0RA_---0LC_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2156_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LC1LD_0LE1RB_1LA0LF_1LE---_------") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2156_05 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RB_0LE0LF_---0LF_1LA1LD_------") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
