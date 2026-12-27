(* BEC7_623.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 623) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_623_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LF1LE_0LF1RC_0LG---_1RB0RC") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_623_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LG_0LE0LC_1LF0LD_1RA1LD_---1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_623_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE0LC_1LF0LG_1RA1LD_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_623_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LC1LD_0LE1RA_0LF---_0LG1RB_1LB1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_623_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LC1LD_0LE1RE_1LG1RF_---0LA_0RF1LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_623_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_---1LE_0LG0LF_1RF1RB_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_623_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LF1LE_0LF0RB_0RC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_623_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA1LE_0LC1LE_0LG0RA_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_623_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA1LE_0LC0LC_1LG0RA_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_623_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA1LE_0LC1LA_0LG0RA_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_623_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1RA0LE_1LF0RF_1LD0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_623_11 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD---_0RE1RD_1LF1RE_0LG0LF_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD---_0LE1LD_1RF1LE_0RG0RF_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_623_12 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0RF_0RE0RC_1LF0RE_0LF0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD0LF_0LE0LC_1RF0LE_0RF0RA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_623_13 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RD_0RE1RD_0RF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LD_0LE1LD_0LF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_623_14 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF1LD_1LE---_0LB0RC_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_623_15 : ~halts (TM_from_str "1RB1LB_0LC1RE_---0LD_1LA1RF_1RB0RE_1LG0LF_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F E B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_623_16 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RD1RA_1RF1RE_0RF---_1RG0RD_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RB_0LD1LA_1LF1LE_0LF---_1LG0LD_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_623_17 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE0LG_1LF0LF_1RC1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_623_18 : ~halts (TM_from_str "1RB1LB_1RC1RG_0RD1RF_1RE1RD_1LA---_0LF0LB_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LG_0LD1LF_1LE1LD_1RA---_0RF0RB_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_623_19 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RB_1LE0LF_1LG1RA_---1RE") c0.
Proof. solve_bec7_vm 1000%N 0%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_623_20 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0RB_1LE---_1LF0LB_1RG0LF_0LA1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_623_21 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LA_1RG0RE_0LA1RF_1RE1RD_0RE---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A F (@nil Sym) (@nil Sym) [1;0;1] [1;0;0] [1;1;1] [1;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_623_22 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LD0LE_1RG1LC_0LF1LC_1RA---_0LF0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=00 d1=11 *)
Lemma bec7_623_23 : ~halts (TM_from_str "1RB1LD_0RC1RG_0LD---_0LE0LD_1LA1LF_1LC1LE_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G B [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_623_24 : ~halts (TM_from_str "1RB1LD_1LC---_1LD1RC_1LE0LD_1RF0RA_1RD0RG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1RD1LC_1RE0RD_1LF0LA_1LD0LG_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
