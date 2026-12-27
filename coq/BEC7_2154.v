(* BEC7_2154.v — 6 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2154) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2154_00 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_1LC---_1LF1RE_0LA0LF_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_1RC---_1RF1LE_0RA0RF_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2154_01 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RD_1LA1RD_1LF1RE_0LA0LF_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LD_1RA1LD_1RF1LE_0RA0RF_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2154_02 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE0LC_0RA1RE_1RA---_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE0RC_0LA1LE_1LA---_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2154_03 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RD0LC_0LB1RE_1LD0RA_1RA---_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0LD0RC_0RB1LE_1RD0LA_1LA---_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2154_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LB0LE_1RA0LF_---1LE_------") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2154_05 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RD1RC_1LE0RD_0LE0LA_---0RC_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1LD1LC_1RE0LD_0RE0RA_---0LC_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
