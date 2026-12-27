(* BEC7_1538.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1538) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_1538_00 : ~halts (TM_from_str "1RB1LA_1LC1RC_---1RD_0RA0LE_0LF0RE_1LG0RD_1RA1LD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D B (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;0;1] [1;1;0;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_1538_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LA1LC_0LF0RA_0RA1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B C [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1538_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LG_1LF1LE_0LF0LC_1LA0LD_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1538_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RA1LE_0LF1RA_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1538_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RE0LD_1LF0LG_1LA0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1538_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RD_1LF0LE_0RF1LC_1RA0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1538_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LB_0LE0RG_1LF1LD_1LA0LD_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1538_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LG_0LE0LC_1LF0LD_1LA1LD_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1538_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_0RE1LD_1RA0LF_1LG---_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1538_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF0LE_0RF1LE_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1538_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_0LA1LB_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1538_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE0RD_0LF0LG_1LF0LA_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1538_12 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD1RE_0LD0LA_1RF1RE_0RG---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_1LD1LE_0RD0RA_1LF1LE_0LG---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1538_13 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD---_0LA1RE_1RF1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD---_0RA1LE_1LF1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1538_14 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD---_0LD0LA_1RF0RF_1RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD---_0RD0RA_1LF0LF_1LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1538_15 : ~halts (TM_from_str "1RB1LB_0LC---_1RE1LD_0LB1LC_0RE1RF_1LA1LG_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1538_16 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RG_0RE1RC_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LG_0LE1LC_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_1538_17 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD1LF_1RE1LB_0RB0RE_0LG1LA_0LE---") c0.
Proof. solve_becpos7_vm 1000%N 4%nat C B (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1538_18 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LA1LD_1LE---_0LB1LG_1RB0RB_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1538_19 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LC_1LG1RE_1RF0RE_0LB0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1538_20 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RB_0LE0LA_0LD1RA_1RC1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LB_0RE0RA_0RD1LA_1LC1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1538_21 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0RE_1LA0LC_1RF0LE_0RF0RG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1538_22 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RD0RE_---1LB_1RF1RC_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0LD0LE_---1RB_1LF1LC_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1538_23 : ~halts (TM_from_str "1RB1LC_1LC0LG_1RD1LB_1RB0RE_1RC0RF_---0RE_1RD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1538_24 : ~halts (TM_from_str "1RB1LC_1RC1LG_0RD1LC_1LB0LE_1RF1LE_1RD0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
