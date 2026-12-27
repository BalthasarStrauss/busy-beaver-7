(* BEC7_1215.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1215) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1215_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD1RD_0RF1LA_0LD0LE_1RG0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD1LD_0LF1RA_0RD0RE_1LG0LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G E E (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1215_01 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RA_1RE0RG_1LA0RD_0LA1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LA_1LE0LG_1RA0LD_0RA1RE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=01 d1=1 *)
Lemma bec7_1215_02 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1RC_1LE1LB_1RD---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G A [0;1] [0;1] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1215_03 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RD1LB_1RE1RG_---1LF_1LC0LA_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1215_04 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RA1LD_1LE1LB_1RA---_1LA0LF_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1215_05 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0LE1LA_1LA---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=00 d1=11 *)
Lemma bec7_1215_06 : ~halts (TM_from_str "1RB0LF_0LC1RE_---0LD_1LA1LD_0RA0RE_1LG0RF_0LA1LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1215_07 : ~halts (TM_from_str "1RB0LF_0RC0RB_1RD---_0LE0LF_0LA1LD_0LG1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1215_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LA1LD_0LE1RF_1RF---_1LA1LF_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1215_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LC_1RE---_0LF1LE_1LA0LC_0RB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1215_10 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RE0LD_1LB0LD_1RA0RF_0LC1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LE0RD_1RB0RD_1LA0LF_0RC1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1215_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB0RD_0RC1LB_---1RA_1RD1LG_0LF1LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1215_12 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RB_1LE0RD_0LE0LA_0LG1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD1LB_1RE0LD_0RE0RA_0RG1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1215_13 : ~halts (TM_from_str "1RB0LF_1RC0RF_0RD1RG_1LE1RA_1RA---_0RE1LG_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0LD1LG_1RE1LA_1LA---_0LE1RG_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1215_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0LC_1RE1LC_1RF0RE_0LA0RB_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1215_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LG0RA_1LA---_0RB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1215_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1RE_1LA0LG_1LE0RD_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1215_17 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RC_0RE0LE_0LF0RE_1LG1LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1215_18 : ~halts (TM_from_str "1RB0LG_0LC0RD_0RE1RD_1RC---_1LF0RE_0LF0LG_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_0LE1LD_1LC---_1RF0LE_0RF0RG_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1215_19 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LE0LF_0RB0LA_1RD---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1215_20 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE0LD_1LB1LB_1LA---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1215_21 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RD1LC_1LB0LE_1RF1LE_0RD0RF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1215_22 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LD1LC_1RB1LF_1RB0RE_0RF0LA_---1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1215_23 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RB_1LE---_0LF1LB_0LA1RC_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1215_24 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA1RB_---1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
