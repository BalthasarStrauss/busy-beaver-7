(* BEC7_1746.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1746) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1746_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RE_1LC1RF_1LG1RC_1LA---_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1746_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_1RC1LC_1LA0LG_1LF1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1746_02 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0RB_1RE1RB_1LF1LE_0LA0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1746_03 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LC_1RA1LE_1LG0LA_---0RG_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1746_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RE_---1LE_1RD0LA_1LA0LG_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1746_05 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1LG_0RE1RC_1LF0RE_0LF0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_1LD1RG_0LE1LC_1RF0LE_0RF0RA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1746_06 : ~halts (TM_from_str "1RB1LF_1RC1LB_0LD0RC_0RB1LE_0LG1LF_0RG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1746_07 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE1LD_0RF0LA_0LC0RE_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1746_08 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LE1LF_0RB---_1RD0LA_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1746_09 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_1RC0LE_1LF1RG_1RB---_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1746_10 : ~halts (TM_from_str "1RB1LG_0RC0LG_1LD---_1RE1LD_0LF0RE_1RD1LB_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1746_11 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LA_1RC1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1746_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RE_1LE0LA_1LC0LF_1RC1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1746_13 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD---_1LE0LD_1RG0RF_1LA1LC_0LF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1746_14 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD0RB_1LD0LE_1RF1RA_1LA---_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1746_15 : ~halts (TM_from_str "1RB1LG_1LB1RC_0LF1LD_1RE1LD_1RC0RE_0LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1746_16 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LC_1RA0LE_1LF0LF_1RA0RA_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1746_17 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LF1LD_0RE0RA_---0LB_1RA1LA_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1746_18 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RD1LA_1RE0RD_1LF1RD_1LC0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_1LD1RA_1LE0LD_1RF1LD_1RC0RF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1746_19 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LB_0LF0RE_1RD0RD_1RB1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1746_20 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD0LB_1LA0LE_1RF0RB_1LD1RE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1746_21 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LA1RD_---0RE_1RF0RD_1RC1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1RA1LD_---0LE_1LF0LD_1LC1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F G A [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1746_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LF_---1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1746_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LE_1LE0RB_---0LF_1LA1LD_1LA1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1746_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0RG_1LE---_0LF1LE_1LA0LE_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.
