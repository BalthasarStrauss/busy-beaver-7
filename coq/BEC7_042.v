(* BEC7_042.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 42) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_042_00 : ~halts (TM_from_str "1RB0LF_1RC1LC_1LD1LC_1RF0LE_0LC1LA_---1RG_1LD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_042_01 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1RC_1LE0LE_1LF1LE_1RA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_042_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LA1LD_1LE1RF_0RB---_0RB1RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_042_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RC1LD_1LE1LB_1LA---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_042_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RF1LE_1LF0LA_1RC---_0RF1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_042_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1RD_1LF0RD_0LA0LD_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_042_06 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LF1RD_0LE0RG_0RB1LB_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_042_07 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0LE0LD_1LF1LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_042_08 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RE1LD_0LC0LB_0LF0RE_1RA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_042_09 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LG1LD_1RC1LE_1LF1LD_0RB0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_042_10 : ~halts (TM_from_str "1RB0RA_0LC1RC_1LG1LD_1LA0LE_1RA0LF_0LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=001 *)
Lemma bec7_042_11 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LA0RE_1LE0RE_1LF0LG_1RA1LD_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_042_12 : ~halts (TM_from_str "1RB0RA_0RC1LC_0LD0RB_1LE1RG_1LG0LF_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_042_13 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1LF---_1RA1LF_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_042_14 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB1LF_1RA1LE_0RG---_0RE0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_042_15 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB---_1RA1LE_0LB1RG_1LF0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_042_16 : ~halts (TM_from_str "1RB0RA_1LC0LG_---0LD_0LE1RD_0LF1LF_1RG0RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_042_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1LB---_1RE1LF_1LE1RA_0LD0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_042_18 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RE0LD_0LC0LE_0LF1RG_---0RG_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LE0RD_0RC0RE_0RF1LG_---0LG_1RB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_042_19 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LD1LA_1LD0LE_1LF0LG_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_042_20 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RG0LD_1RE---_1LE0LF_1RA1LF_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_042_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LF0LD_1LE0LF_1LC---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_042_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE1LG_1LC0LE_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_042_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_0LE0LB_0LF0LD_1RC---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_042_24 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD1LC_1LE---_1RA1LE_1RB0LG_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
