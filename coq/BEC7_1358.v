(* BEC7_1358.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1358) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1358_00 : ~halts (TM_from_str "1RB0LF_1LC1LF_1LD0LB_1RE1LG_1RA0RE_1LA0RC_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1358_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RD0RD_1LA1LD_1LA0RE_1LG1LC_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1358_02 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0LC_1LA0LG_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1358_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LF_1LB1LG_---0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1358_04 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD0RA_1RF1RE_1RD0RE_1LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1RC_1LD0LA_1LF1LE_1LD0LE_1RG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1358_05 : ~halts (TM_from_str "1RB0LG_0LC0RC_1LG0RD_1RE1RF_0LD0RE_0RB---_0LA1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1358_06 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RF0LD_1LA1LF_0RB1RA_1LG---_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1358_07 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1RE1LB_0LF---_0RB1RA_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1358_08 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LD1LC_1RB1LF_1RB0RE_1RB0LA_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1358_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LB_---1LE_1RF0LE_0RF0RB_0LD1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1358_10 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LF0RD_---1RE_0RB1RD_0LA0LF_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1RF0LD_---1LE_0LB1LD_0RA0RF_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1358_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LB_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1358_12 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0LC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1358_13 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RF1LE_---0LA_1RC1LG_1LD1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1358_14 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LG_1RF0LG_1RA1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1358_15 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1RE1RF_1RA1LF_1LE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1358_16 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1RE---_1RA1LE_0LG0RE_0RB1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1358_17 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LD_1RF0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1358_18 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LF0LD_1LE1LC_0LB0LC_1RA1RG_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1358_19 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RF0LD_1RE0LG_1LE0LF_1RA---_0RD1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1358_20 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1LE1RB_0LF1LB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1358_21 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LE1LD_0LC0LB_1LF---_1RA1LF_0LF0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1358_22 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RA1LD_0LE0RF_0LF---_0RB1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1358_23 : ~halts (TM_from_str "1RB0RA_0LC1RG_---1LD_0LE1LF_1RF0LD_1RA1RG_1RC1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1358_24 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LE1LD_0LE0RC_1LF0LC_1RA1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
