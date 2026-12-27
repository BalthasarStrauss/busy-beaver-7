(* BEC7_117.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 117) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_117_00 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RE1LD_1LC1LA_0RF0RE_1LF0LD_---1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_117_01 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LA0RC_1RF---_1LB0RF_0RC0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_117_02 : ~halts (TM_from_str "1RB0LG_0LC1RB_1LD1RC_0LA0LE_1RF0LE_0RF0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_117_03 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1LD_1LC1LA_0RB0LE_1RB0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_117_04 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0LC_1RE1LC_1RF0RE_1LA1RA_0LF0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_117_05 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD---_1LD0LE_1RF0LA_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_117_06 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0LC_1RE1LC_1RF0RE_1LA1RE_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_117_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1RD_0RB1RD_0RG1LF_---0LA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_117_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1RD_0LE1LD_1RA0LF_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_117_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LA0LD_1LE---_1LF1RA_0RB1RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_117_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_0LB1LB_0RB---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_117_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RG1LD_0LE1LB_1LA---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_117_12 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LF1LA_1RE0LD_0RE0RB_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_117_13 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LF1LA_1RE0LD_0RE0RB_1RB1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_117_14 : ~halts (TM_from_str "1RB0LG_1LC1LE_---1LD_1LA1RE_1RF0LE_0RF1RB_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_117_15 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RD1LB_1RA0RD_1LF0LG_0LC0LA_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_117_16 : ~halts (TM_from_str "1RB0LG_1RC0RE_0RD---_1RE0RB_1RF1RE_1LA0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_0LD---_1LE0LB_1LF1LE_1RA0LE_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_117_17 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD0RE_1LE---_1LA0RF_1RE1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_1LD0LE_1RE---_1RA0LF_1LE1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_117_18 : ~halts (TM_from_str "1RB0LG_1RC1LA_0LD0RG_0RF1RE_0RF---_1LG1RD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RA_0RD0LG_0LF1LE_0LF---_1RG1LD_0RA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_117_19 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_117_20 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA0LF_1LE---_0LB1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_117_21 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LB_1LF---_0LA1LA_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_117_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_0RD0LE_1LG1LF_1LA---_0RA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_117_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_1RF1LE_0RB0LA_0LD0RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_117_24 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD1LF_0LB1LE_---0LA_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
