(* BEC7_1502.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1502) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RG_1LE0LE_0LF1LE_1LA---_1LD1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LA_1LD1LE_0LF1RE_---0LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1502_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0RA_0LE1LD_1LG1LF_0LD---_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0RG_1LE---_0LA1LF_0RG0LC_1RC0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_04 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LD0LA_1LC0LE_1LF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1502_05 : ~halts (TM_from_str "1RB1LA_0RC0RE_1RD1LF_0LA0RG_0LF---_1LC0LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_06 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LD---_1LE0RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RD---_1RE0LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_07 : ~halts (TM_from_str "1RB1LA_1LA0RC_0LD1RC_1RD1RE_1RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_0RD1LC_1LD1LE_1LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1502_08 : ~halts (TM_from_str "1RB1LA_1LC0LC_1RD1LB_1RE0RD_1RF1RG_1LC---_1RA1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_09 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LD1RC_0LG0LA_1RF1LE_0RB0RF_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_10 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LG1LD_0LE0RA_1RF1LE_0RB0RF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1502_11 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC1RD_0LD1LE_0LF1RA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_12 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RE1LD_1LA---_1LF0RE_0LG0LC_0LC1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RD1LB_1RE1RD_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LD1RB_1LE1LD_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1502_14 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_0LE0LG_1RF0LE_0RF0RB_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_15 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LG1LD_1RA---_1RF0LE_0RF0RB_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1502_16 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE1RB_1RC---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_17 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LD1RC_---1LE_1LB0LA_1RG0LF_0RG1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_18 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE0LD_0RE---_1LF0LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1502_19 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LE1RD_1RC1RD_1LF0RE_0LF1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1RE1LD_1LC1LD_1RF0LE_0RF1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1502_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RA_0LF1RG_1RD1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1502_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_0LF1RE_0RD---_1LG1LD_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1502_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_1LF1LE_0LF1LE_1RA0LG_---0RC") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1502_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RE0LD_1LF1LG_1LA0LE_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1502_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RF1LD_1LF1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
