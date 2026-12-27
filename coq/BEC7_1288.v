(* BEC7_1288.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1288) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1288_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LG_1LF1LE_0LD0LE_1LA1LC_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1288_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RE0LD_1LF0LE_1LG0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1288_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LG_1LE1RE_1LF0LC_1LA0LD_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1288_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1RF1LE_0LF1LD_0RC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1288_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1LA1LE_0LC0RF_1RG1LD_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1288_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA1LE_0LG0LC_---1RA_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1288_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LA_0LE1LD_0LF---_0LG1RA_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1288_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1RA1LE_0LG0LF_0RE---_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1288_08 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD1RG_0RE---_1LF0RE_0LF0LA_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_1LD1LG_0LE---_1RF0LE_0RF0RA_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1288_09 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD---_1LD0RE_1LF1RE_0LA0LF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD---_1RD0LE_1RF1LE_0RA0RF_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1288_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_0LF0LG_1RD---_0RE0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1288_11 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RB_1RF0LE_0LD1LC_0RG0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD0LB_1LF0RE_0RD1RC_0LG0LA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E C [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1288_12 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC1LA_---0RE_1LF1RE_1LE1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC1RA_---0LE_1RF1LE_1RE1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1288_13 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF1LD_1RE---_0LB1LE_1RG0LF_0RG0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1288_14 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RF_1RE1LA_1RC0LG_0RC0LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1288_15 : ~halts (TM_from_str "1RB1LC_0LA0LB_0RD0RE_1RF1RE_1RC0LG_1RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0LD0LE_1LF1LE_1LC0RG_1LG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1288_16 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD1LF_1RE---_1RG1LF_0LE0LF_0RB0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1288_17 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD1LB_1LA0LG_1RF1LE_0RB0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1288_18 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1288_19 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_0RE1RC_1RF---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_0LE1LC_1LF---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1288_20 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RC0LD_0RB1LD_1LG1LF_1RC0LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1288_21 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LE_0RE---_0LF1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1288_22 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LA_1RA1LE_---1LF_1RC0LG_0RA0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1288_23 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA0RD_0LE0LD_1LA0LG_1RA0RB_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1288_24 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_0LG0RF_1RE0RC_---1LB") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
