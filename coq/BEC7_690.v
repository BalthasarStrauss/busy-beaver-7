(* BEC7_690.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 690) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_690_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0RC_1LE0LG_0LA0LF_1LD---_0LF0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_690_01 : ~halts (TM_from_str "1RB1LA_0RC0RD_0LD0RG_1RE1RD_1LF0RE_0LF0LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LD_0RD0LG_1LE1LD_1RF0LE_0RF0RA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_690_02 : ~halts (TM_from_str "1RB1LA_1LA0RC_1LG1LD_0LE---_1RF0LD_0RF0RC_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_690_03 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_0LE0RA_1LA---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_690_04 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_1LE0RA_1RA---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_690_05 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC0LD_0RE1LA_1RF---_0RG1RE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC0RD_0LE1RA_1LF---_0LG1LE_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_690_06 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC1RD_0LF1LE_0LD1RA_1RA1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_690_07 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RD0LD_1LE1RB_1LF0LG_1LA1RC_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_690_08 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF0RD_1RA0LE_1LF1LD_1LG0LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_690_09 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RF1LD_1LE1LG_0LC1LB_1LA1RE_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_690_10 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_1LE1RB_1RF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_690_11 : ~halts (TM_from_str "1RB1LA_1LC1RC_0LA0RD_0RE1RD_0RF---_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LC_0RA0LD_0LE1LD_0LF---_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_690_12 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LC1LA_1LG1RE_0RF0RG_0LB---_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_0RC1RA_1RG1LE_0LF0LG_0RB---_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_690_13 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LC1LA_1RG1RE_0RF0RG_0LB---_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_0RC1RA_1LG1LE_0LF0LG_0RB---_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_690_14 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LD1RC_0RE1RD_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0RD1LC_0LE1LD_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_690_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RA_1LG0LF_1LE---_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_690_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RA_0LF---_0LG1LE_1RA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_690_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1LE_0RE1LA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_690_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_0RC1LE_0LF1LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_690_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LG1LC_1LF0RA_0LD0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_690_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LG1LC_1LF0RA_0RD0RC_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_690_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LE_1RA0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_690_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LA1LE_0LF1LA_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_690_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RG1LF_0LE---_1LG1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_690_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0RA1LE_0LF0LD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
