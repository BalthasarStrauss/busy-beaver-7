(* BEC7_1229.v — 10 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1229) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1229_00 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LC1LA_0RE1LA_0RF1RE_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_0RC1RA_0LE1RA_0LF1LE_1RG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1229_01 : ~halts (TM_from_str "1RB1RG_1LC---_0LD0RD_1LF1RE_0RC1RG_0LA0LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RD0LD_1RF1LE_0LC1LG_0RA0RF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1229_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF1LD_0LE1RE_0RB1RE_0RD0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF1RD_0RE1LE_0LB1LE_0LD0RF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1229_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1229_04 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RG1RF_1LA0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LG1LF_1RA0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1229_05 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LC0LD_1RE1RB_1RF---_0LA1RD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LG_0RC0RD_1LE1LB_1LF---_0RA1LD_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_1229_06 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0LE0RE_1RF1RC_1RA0RD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0RE0LE_1LF1LC_1LA0LD_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D C (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1229_07 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1LF_1RF---_0LD0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1RF_1LF---_0RD0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1229_08 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_0RE0LD_1LC1RF_0LC0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_0LE0RD_1RC1LF_0RC0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1229_09 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RC_0LD0LE_1RA1RC_---1RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LC_0RD0RE_1LA1LC_---1LG_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
