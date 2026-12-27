(* BEC7_989.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 989) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_989_00 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LA0LD_1LE---_1LF0RE_0RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_989_01 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RE1LD_1LA---_1LF0RE_0LG0LC_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_989_02 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RD1RC_0RE1RG_1LF0RE_0LF0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_1LD1LC_0LE1LG_1RF0LE_0RF0RA_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_989_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RF1RD_---0LB_1RC0RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1LF1LD_---0RB_1LC0LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_989_04 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RE1RD_0RB1RD_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1LE1LD_0LB1LD_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_989_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RA_0LF1LE_1RB1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_989_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LG1LC_0LF0RA_0RB0LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_989_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LG_1LA0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_989_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RE0LD_1LF1LG_1LA0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_989_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_0RG1LF_0RG---_1LB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_989_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RF_1RE1LG_0RF0LA_1LF0LD_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_989_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RG_0LE0RF_1LF0LE_1LA1LD_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_989_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0LG1LE_0LF1RE_0RC1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_989_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF1LF_0RC1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_989_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA1LE_0LG0LC_---1RA_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_989_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA0LE_0RF1LF_1LG---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_989_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA0LE_1LC1LF_1LD---_0LF0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_989_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1RA1LE_0LC0LF_0RG---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_989_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LA1LE_0LG0LF_0RE---_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_989_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1RA1LE_0LG0LF_0RE---_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_989_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_0RC0RF_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_989_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_0RC1LF_1RA---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_989_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1LA1LE_0LF0RA_1LC0LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_989_23 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA---_0RE1RD_1LF0RE_0LF1LG_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA---_0LE1LD_1RF0LE_0RF1RG_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_989_24 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD0RG_0RE1RD_1LF1RE_0LA0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD0LG_0LE1LD_1RF1LE_0RA0RF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
