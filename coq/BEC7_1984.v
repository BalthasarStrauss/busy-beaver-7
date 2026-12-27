(* BEC7_1984.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1984) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1984_00 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_0LG1RF_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_0RG1LF_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1984_01 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1RE1LF_1RB1RD_0RG1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1LD1RA_1LE1RF_1LB1LD_0LG1LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1984_02 : ~halts (TM_from_str "1RB0LA_0LC0RD_0RA1LB_0RE1RG_1RF1RD_1LA1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_0LA1RB_0LE1LG_1LF1LD_1RA1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1984_03 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RD_1LA1LE_1RE1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LD_1RA1RE_1LE1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1984_04 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RE_1RG0RF_0LE0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LE_1LG0LF_0RE0LE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1984_05 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LD1LA_0RE1LF_1RE1RA_0RA0LG_---0LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat A B B [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1984_06 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0RC_1RB1RF_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0LC_1LB1LF_1LE1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1984_07 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RC1LA_0RF1RE_1RF0RG_1RB1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LC1RA_0LF1LE_1LF0LG_1LB1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1984_08 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RD0LC_1RE0RG_0RB1LB_1LA1RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LD0RC_1LE0LG_0LB1RB_1RA1LF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1984_09 : ~halts (TM_from_str "1RB0LB_0RC0LC_1RD1LG_0LE0RD_1RB0LF_1LA1LB_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1984_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_0RA0LG_0RF0LA_0LB1RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1984_11 : ~halts (TM_from_str "1RB0LB_1LC1RB_---0LD_1LA0RE_1RF0RE_1LG1RE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LB_---0RD_1RA0LE_1LF0LE_1RG1LE_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1984_12 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD1LC_1RE0RD_0LF1LA_1LD0RE_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1984_13 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0RG_0LF1LE_1LA1LD_1RG---_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1984_14 : ~halts (TM_from_str "1RB0LC_0LA1LD_1LA---_1LE1RD_1RF1LE_1RG0RF_0LG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1984_15 : ~halts (TM_from_str "1RB0LC_0LA1RE_0LD1LF_1LA1LD_1LA0RE_1RD0LG_---1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1984_16 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LF_1LE0LC_1RF1RE_1LA0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LG_0RD1RF_1RE0RC_1LF1LE_1RA0LE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1984_17 : ~halts (TM_from_str "1RB0LC_1LA0LE_0RD0RC_1LE1RC_0LB0RF_1RD1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_0LD0LC_1RE1LC_0RB0LF_1LD1LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1984_18 : ~halts (TM_from_str "1RB0LC_1LA1LF_0RD0RC_1LE1RC_0LB---_0LE1LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1984_19 : ~halts (TM_from_str "1RB0LC_1LA1RA_0RD0LA_1RE0RF_1RB1RC_1LD1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LA_0LD0RA_1LE0LF_1LB1LC_1RD1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1984_20 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LA0LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1984_21 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LG_1LE1LA_1RF0LD_0RF1RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1984_22 : ~halts (TM_from_str "1RB0LC_1RC0RB_0LD1LC_1RA1LE_1LF1LC_0LG---_0LE1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1984_23 : ~halts (TM_from_str "1RB0LD_0LB1LC_1RD1LF_1RE1RD_1RF---_1LB0RG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1LD1RF_1LE1LD_1LF---_1RB0LG_0LF0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1984_24 : ~halts (TM_from_str "1RB0LD_0LC1LE_0RE0LD_1LA---_1RF1LE_0LG0RF_0RE1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
