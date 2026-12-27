(* BEC7_230.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 230) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_230_00 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD1RB_1RE---_1LF0RG_0LF0LA_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1LD1LB_1LE---_1RF0LG_0RF0RA_0LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_230_01 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1LD_1LF1RD_0LG---_0LE1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_230_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RC_1LA0LG_1LA0LF_---0LD_1LD1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_230_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RC_1LE0RF_1LA0LF_1LG1LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_230_04 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB0RG_0LF1RF_0LA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_230_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LD_1RF---_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_230_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_1RB1RE_1LF0LE_1LG0LA_1RB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_230_07 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RD0LA_1LF0LG_1RB0LA_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_230_08 : ~halts (TM_from_str "1RB1LE_1RC1LE_1LD0RF_1LF0LB_1LD0LG_0LA0RF_---0LC") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E F (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_230_09 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1RF_0RC0LE_1LB1LA_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_230_10 : ~halts (TM_from_str "1RB1LF_0LB1RC_0LD0RE_1LA1LD_1RC0RC_1LE0LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_230_11 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LC_0LE1LD_1RA0LA_1LG---_1LD0LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_230_12 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RG1LD_0LE0LF_0LF---_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=01 *)
Lemma bec7_230_13 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LC_0LE---_1RA0RE_1LA1RG_1LF0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_230_14 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD1RC_0RB0LD_0RF---_1LB0RG_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_1RD1LC_0LB0RD_0LF---_1RB0LG_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_230_15 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RE_0LE0RD_0LA1LB_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_230_16 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_1LA1LE_1RG0RC_1LA0LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_230_17 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_1RC1LC_1LA1LG_1RC1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_230_18 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0RF_1RA1LE_---1LC_0RC1RB_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_230_19 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LC1LD_1RA0LE_1RA1LG_0LD1LF_1LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_230_20 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LF_0LE1LD_1LF0LG_1LA1RB_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_230_21 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD0RC_0RE1RG_1LF0RE_0LF0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LC_1LD0LC_0LE1LG_1RF0LE_0RF0RA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_230_22 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE0LE_1LF1RG_1RB---_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_230_23 : ~halts (TM_from_str "1RB1LG_0LC1LB_1LE0RD_1LA1RD_1RF1LE_0RD0RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_230_24 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RB_1RE1RA_0LF0LD_1LG0LF_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C B [1] [0] [0;1] [1;0] 5000%N. Qed.
