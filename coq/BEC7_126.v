(* BEC7_126.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 126) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_126_00 : ~halts (TM_from_str "1RB1LA_1LB1RC_1RG0RD_0RE1RD_1LF1RE_0LA0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB1LC_1LG0LD_0LE1LD_1RF1LE_0RA0RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_126_01 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LA1LD_1RB0LG_1RF1LE_0RB0RF_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_126_02 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LG0RD_---0LE_1RF1LE_0RB0RF_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_126_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RE0LD_0LC0RF_0RD---_1LG1RF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LE0RD_0RC0LF_0LD---_1RG1LF_0LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_126_04 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC0LD_1LE---_0RF0RA_0RG1RE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC0RD_1RE---_0LF0LA_0LG1LE_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_126_05 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LD1RB_1RA0LE_1LF0LG_1LB---_1RD1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_126_06 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LE1LD_1LC1RF_1RD0LG_---0RD_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_126_07 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RC1RD_1LG1LE_1RC0LF_0LE---_0LA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_126_08 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RE1RD_0LA1RC_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LE1LD_0RA1LC_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_126_09 : ~halts (TM_from_str "1RB1LA_1LC0RD_---1LD_1RE1RD_0RF1RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_---1RD_1LE1LD_0LF1LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_126_10 : ~halts (TM_from_str "1RB1LA_1LC0RD_0RE1RD_0LA1RC_0RF---_1LG0RF_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0LE1LD_0RA1LC_0LF---_1RG0LF_0RG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_126_11 : ~halts (TM_from_str "1RB1LA_1LC0RE_0RD1RC_1LE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0LD1LC_1RE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_126_12 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_1RB1LG_1RF0LE_0RF0RB_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_126_13 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LG0RD_---1LE_1RF0LE_0RF0RB_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_126_14 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE0RA_1RA---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_126_15 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE1RD_---1RC_0RG0LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_126_16 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_0LE0RA_0RF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_126_17 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_1LE---_0RF0LG_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_126_18 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RD1RC_1RE0RC_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_1LD1LC_1LE0LC_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_126_19 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LD0LC_1RD1LA_1RA0RF_0RG1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_0RD0RC_1LD1RA_1LA0LF_0LG1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_126_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RD_1LA0LF_1LG---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_126_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RD_1LF---_1RA0RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_126_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_0LF---_1RG1LE_1LG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_126_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RB_1LG0LF_1LE---_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_126_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0RE_0RA1LE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
