(* BEC7_012.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 12) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_012_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_---1LE_0LG1LF_0RC1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_012_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_0RG1LF_0LE---_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_012_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RB1LF_0RG---_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_012_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LF1LC_0RE1LA_0LG1LD_1RA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_012_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LA_0LE0LG_1LF0RG_0LE0LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_012_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE0RF_1LF0LG_1LA1LD_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_012_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LA1LE_0LF0LC_0LG0LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_012_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD0LD_0LE0LA_1LF1LC_0RB0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_012_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD0LG_0LE0LC_1LA1LF_0LE0LD_---0RA") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_012_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD0RD_1LE1RD_---0LF_0LG1LF_1LA0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_012_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD1RB_0LE---_1RF1LE_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_012_11 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RC_1LG1LE_1LF0RF_1LB0LD_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_012_12 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD0RG_1RE1RD_1LF0RE_0LF0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD0LG_1LE1LD_1RF0LE_0RF0RA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_012_13 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RE1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LE1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_012_14 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD---_0RE1RG_0LE0LA_1RG1RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD---_0LE1LG_0RE0RA_1LG1LF_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_012_15 : ~halts (TM_from_str "1RB1LB_0LC---_1LE1LD_0RA0LB_1RF1LE_0RG0RF_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=10 *)
Lemma bec7_012_16 : ~halts (TM_from_str "1RB1LB_1LA0RC_0LD1RC_1LF0RE_0RD1RG_1LF0LB_---1RF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;1] [1;0] [1;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_012_17 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_1LE1LB_1RF1LE_1RG0RF_0LD0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_012_18 : ~halts (TM_from_str "1RB1LC_0LC1LE_---1LD_1LA0RE_0RD1RF_1RD0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_012_19 : ~halts (TM_from_str "1RB1LC_0LC1LE_0LA1RD_1LB---_1RF1LE_0RG0RF_0LD0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_012_20 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LE_0RB---_0LF1LE_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_012_21 : ~halts (TM_from_str "1RB1LC_1LC0LG_1RD1LB_1RB0RE_1RC0RF_---0RE_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_012_22 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_1LE---_0LA0LF_1RG0RF_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LD_1RA0RC_1RE---_0RA0RF_1LG0LF_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C A [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_012_23 : ~halts (TM_from_str "1RB1LD_0LC1RG_---0RD_0LE1RC_1LF0LF_1LA0LE_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_012_24 : ~halts (TM_from_str "1RB1LD_1RC0LD_0RD0RC_1RE0LA_0RF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_0LD0LC_1LE0RA_0LF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
