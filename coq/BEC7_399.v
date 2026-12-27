(* BEC7_399.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 399) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_399_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE1LF_---0LF_1RC0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_399_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0RF_0LF1LE_1LA1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_399_02 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LA0RB_1LD1LE_1LG1RF_---0LA_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_399_03 : ~halts (TM_from_str "1RB1LA_1LA1RC_1LG0LD_1RE1LD_0LF0RE_0RB1LF_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_399_04 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA0LD_0RE1LG_0RB0RE_1RE1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_399_05 : ~halts (TM_from_str "1RB1LA_1LC0LF_0RD1LD_1LE0LA_1RB---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_399_06 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LA1LD_0LE0LG_1RF---_0RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=0 d1=1 *)
Lemma bec7_399_07 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE1RB_1RF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 1000%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_399_08 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA0LD_1LE1RE_1LF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_399_09 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LF1RD_1LE0RD_0LE0LC_1RF0RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0RF1LD_1RE0LD_0RE0RC_1LF0LB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_399_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RA_0LF---_1RG1LE_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_399_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RB_1LG0LF_1LE---_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_399_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RD_0LG1LF_---1LA_1RB1LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_399_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0LE_1RA0LG_1LA1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_399_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LG0LE_1RF---_1RB1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_399_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LG0RE_1LA0LF_1RE1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_399_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1RD_0LD1LE_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_399_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1RD_0LE---_0LG1LF_0LE1RA_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_399_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_1RA1LE_0LD1RF_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_399_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RA1LE_0LF0RE_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_399_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_1LE0RC_0LF1LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_399_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RF1LD_1LF1LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_399_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LG1RE_0LF---_1LC0RE_1RF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_399_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LG1LC_0LF1RA_0RA---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_399_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0RC1LD_1RC0LF_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.
