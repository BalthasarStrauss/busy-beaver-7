(* BEC7_1863.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1863) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1863_00 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RE_1LE0RD_0LE0LA_---1LG_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0LE_1RE0LD_0RE0RA_---1RG_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1863_01 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RG_0RE---_1LF1RE_0LA0LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LG_0LE---_1RF1LE_0RA0RF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_1863_02 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA1RC_1RE1RB_1LF1RB_0LG0LE_---0LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [0;1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1863_03 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LD1RA_---1LE_1RF0LG_0RF1RC_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1863_04 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LC0LD_1RE0LF_1RF---_1RD1RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RC0RD_1LE0RF_1LF---_1LD1LA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1863_05 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD0RC_1RE0LA_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD0LC_1LE0RA_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1863_06 : ~halts (TM_from_str "1RB1LB_1RC1LB_0LD1RG_0RE1RD_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RB_0RD1LG_0LE1LD_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1863_07 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD0RB_1RF0LE_0LD1LC_---1RG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LB_1RD0LB_1LF0RE_0RD1RC_---1LG_0RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1863_08 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD0LE_1RA0RD_0LF0LG_0RD1LE_1LC---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1863_09 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD0LE_1RA0RD_0LF0LG_0RD1LE_1RB---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1863_10 : ~halts (TM_from_str "1RB1LC_0LA1RA_1RD0LE_1LF1LE_---0LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1863_11 : ~halts (TM_from_str "1RB1LC_0LA1RA_1RD0LE_1LF1LE_---0LD_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1863_12 : ~halts (TM_from_str "1RB1LC_0LC---_1RD1LC_1RA0RE_0RF1RE_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1LD1RC_1LA0LE_0LF1LE_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1863_13 : ~halts (TM_from_str "1RB1LC_0LC0LE_---1LD_1LA0RE_0RD1RF_1RD0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1863_14 : ~halts (TM_from_str "1RB1LC_0LC0RG_1RA1LD_1LE0LA_1RF---_0LC1LF_1LF0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1863_15 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1LG_1LE---_1RA0LF_1RA1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1863_16 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0RG_1LA0LC_1RF1LE_1RD0RF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1863_17 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0RE_0LE0RB_1LF0LE_1LA1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1863_18 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LE_0RE---_0LF1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1863_19 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0LD_1LE1RC_1RF1LD_0LG0RF_1RE1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1863_20 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RD1LB_1LF0LE_1LD---_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1863_21 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RG_1LA0LE_1LD0LF_0LD---_0LA0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1863_22 : ~halts (TM_from_str "1RB1LD_0LC0RB_1LF1RD_1LE---_1LA1LF_0RG0LA_1RC1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1863_23 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LC_1LA0LE_1LF0LG_0RB---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1863_24 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1RD_1LA0RE_0LC0LF_1LG---_0RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.
