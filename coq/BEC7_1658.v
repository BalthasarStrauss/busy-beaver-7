(* BEC7_1658.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1658) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1658_00 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE0LG_1RF---_1RB1LF_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1658_01 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_0LE1LD_1RF0LA_1RB1RC_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1658_02 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LA0LB_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1658_03 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD0LC_1RE1LC_1RF0RE_0LA1RE_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1658_04 : ~halts (TM_from_str "1RB1LG_0RC0LE_1LD0RF_1LB0RG_0LB---_1RA1RF_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1RD0LF_1RB0LG_0RB---_1LA1LF_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1658_05 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LD_0LF1LC_1LA0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1658_06 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE0LF_1LB0LD_1LG1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1658_07 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE1RF_---0LF_1RC1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1658_08 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RF_1LE0RE_0LE1LA_---1RA_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD1LF_1RE0LE_0RE1RA_---1LA_0RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_1658_09 : ~halts (TM_from_str "1RB1LG_0RC1RA_0LD1RF_1LE---_0LF0LE_0RB1RD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_0RD1LF_1RE---_0RF0RE_0LB1LD_0LG0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1658_10 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD1LC_1RE0RD_1LF0RE_0LB0LA_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1658_11 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LD1LB_0RB0LG_1RF1LE_0RB0RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1658_12 : ~halts (TM_from_str "1RB1LG_1LC0LG_1RA1RD_0RA1RE_1LF1RE_1LC0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RG_1LA1LD_0LA1LE_1RF1LE_1RC0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1658_13 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_1LD1LE_1RF0LE_0RF1RB_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1658_14 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LF1LD_1RE0LD_0RE0RB_1LD0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1658_15 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LE1RE_1LB1RF_---1RG_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RE1LE_1RB1LF_---1LG_0LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1658_16 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RE0LD_1LB0LC_0RA0RF_---1RG_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LE0RD_1RB0RC_0LA0LF_---1LG_0LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1658_17 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LA0LD_1LE1LD_1RF0LE_0RF0RB_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1658_18 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RC_0RG0LE_0LA1LF_1LC1LE_0LB1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1658_19 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RC_0LE0LD_1RE0RF_1LD1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LC_0RE0RD_1LE0LF_1RD1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1658_20 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1RD_0LD1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1658_21 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_0LA1LC_0RE1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1658_22 : ~halts (TM_from_str "1RB1LG_1RC0RD_0RD0RC_1LD0LE_1LF1LA_1RC1LE_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1658_23 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LD0LA_0LE1LD_1RA0LD_1RB0RB_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1658_24 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_1RB1LE_---0LF_1LG0LA_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
