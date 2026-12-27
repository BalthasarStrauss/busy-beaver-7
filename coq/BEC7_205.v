(* BEC7_205.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 205) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_205_00 : ~halts (TM_from_str "1RB0LG_0LC1RC_0LD1LC_1RE1LE_1RF1LA_1LC0RF_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_205_01 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LB0RD_1LA---_0RF1RE_1LD0RF_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_1RB0LD_1RA---_0LF1LE_1RD0LF_1RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_205_02 : ~halts (TM_from_str "1RB0LG_0RC1RG_1LD1RA_1LE---_1LF1RE_1LA0LF_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LG_1RD1LA_1RE---_1RF1LE_1RA0RF_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_205_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA1LE_1RD1LF_0RF0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_205_04 : ~halts (TM_from_str "1RB0LG_1LC1LE_0LD0RC_1RE1RF_1RC1LE_1LA0LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_205_05 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD1LC_1RE---_1RF0LE_0RF1LA_0LE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_205_06 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LF1LD_0LE---_1LB0LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_205_07 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_0RF1LE_1LF0RF_0LA1LF_0LB1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_205_08 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RE1LE_0LF0LE_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_205_09 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LA_1RF1LE_1LD0LE_0RA0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_205_10 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1LB_0LE0RF_1LF1LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_205_11 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1LB_0LE0RG_1LF1RB_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_205_12 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1RD_0LE0RG_1LF1LB_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_205_13 : ~halts (TM_from_str "1RB0RA_0LC0RG_---1LD_0LE1LB_1LF0LA_1RA1LF_0LF0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_205_14 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE0LD_1RE1LE_1RA0LF_1LC1LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_205_15 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF1LD_0LE0LG_1LC1LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_205_16 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LG1LD_1LE1LF_1LF1LD_0RB0LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_205_17 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD1LG_1LE0LC_1RF0LC_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_205_18 : ~halts (TM_from_str "1RB0RA_1LC---_0LE0RD_1RA1RE_0LF0LC_1LG1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_205_19 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RG_1RE1LF_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_205_20 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RF1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_205_21 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LB_1RE---_1LF0LF_1RG1LE_0RE0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_205_22 : ~halts (TM_from_str "1RB0RA_1LC0LF_---1LD_1LE0RB_1RB0LG_1RA1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_205_23 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0LG1RF_0RD0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_205_24 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG0LD_1LE1LC_0RB1LE_1RA1LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.
