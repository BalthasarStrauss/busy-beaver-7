(* BEC7_773.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 773) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_773_00 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RD1RC_1LD0RE_1LF1RE_0LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1LD1LC_1RD0LE_1RF1LE_0RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_773_01 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RD1RC_1LE0RC_0RA0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1LD1LC_1RE0LC_0LA0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_773_02 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RE1RD_---1RC_1LF0RE_0LF0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1LE1LD_---1LC_1RF0LE_0RF0RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_773_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RA_0LF0RG_1RD1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_773_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LF1LE_0LF0RA_1LG0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_773_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_1LE0RC_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_773_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LB1LE_0LF1RA_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_773_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1RG1LE_0LC0RF_0RG0LB_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_773_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA0LE_1LC1RC_0LG0RD_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_773_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA1LE_0LC0RF_0LG0RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_773_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA1RE_0LC1LE_0LG0RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_773_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LG1LE_0LF0LF_1LD0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_773_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_0LF0LF_1RG---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_773_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RF_1LA1LE_0LG0RC_---1RC_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_773_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LA1LE_0LF0LF_1LD0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_773_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RG_1RA1LE_0LF0RB_1LC0LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_773_16 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0LC_0RE1RD_1RF0RG_1LC1RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA0RC_0LE1LD_1LF0LG_1RC1LF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_773_17 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD1RG_0RE---_1LF0RE_0LF0LA_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD1LG_0LE---_1RF0LE_0RF0RA_1LF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_773_18 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RG_0RE---_1LF0RE_0LF1LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LG_0LE---_1RF0LE_0RF1RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_773_19 : ~halts (TM_from_str "1RB1LB_0LC---_1RD1LC_0RE0RD_0RF0LA_1LF0LG_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_773_20 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD---_1RE0RF_1LA0RG_0LB1RD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD---_1LE0LF_1RA0LG_0RB1LD_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_773_21 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD---_1RE1RD_1LA0RG_0RE0LB_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD---_1LE1LD_1RA0LG_0LE0RB_1LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_773_22 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RC_0RE1RC_1RF---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LC_0LE1LC_1LF---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_773_23 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RF1RE_1RG1RC_1RE---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LF1LE_1LG1LC_1LE---_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_773_24 : ~halts (TM_from_str "1RB1LC_0LA1RA_0LD0LF_1RE1LD_0RB0RE_0LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
