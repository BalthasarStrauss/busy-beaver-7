(* BEC7_375.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 375) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_375_00 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RA0LD_1RE0LD_0RE0RB_1LA1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_375_01 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD0LB_1LE1RF_1LC1RG_---0RG_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RC_0LD0RB_1RE1LF_1RC1LG_---0LG_1LE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_375_02 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_0LE0RD_1RC1LF_---0LA_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_375_03 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LE1LA_1RF---_1LB0RF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_375_04 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RG_0LE0LE_1LA0LD_0RG---_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LG_0RE0RE_1RA0RD_0LG---_1LC0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_375_05 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD0LC_0RD1RE_1LF0RE_0LB0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_375_06 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RD1LA_1RE1LD_0LF0RE_0RC0RA_0RF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_375_07 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF1LD_0LE---_0LB0LE_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_375_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_0LE1LD_1RA1RB_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_375_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LA1LD_1LE1LD_0RB---_0RB1RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_375_10 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LA0LD_0LE1LD_1RF1LE_0RB0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_375_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0RF_0RC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_375_12 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE1LG_1LF0LD_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_375_13 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0LC0LD_1RF---_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_375_14 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LG0LD_1LE1RC_1RF0RC_---1RA_1LE1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_375_15 : ~halts (TM_from_str "1RB0RA_0LC0RF_0RE1LD_0LE0LB_1LF0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_375_16 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RA1LD_0LE1LC_1RC0LD_0RG0RE_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_375_17 : ~halts (TM_from_str "1RB0RA_0LC1LC_0LD1LC_1RE1LE_1RA1LF_1RC0LG_---0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_375_18 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1RD1LB_0LF1LB_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_375_19 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE1LD_0LE---_0RB0LC_1RG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_375_20 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LE1LD_0LC1LF_1RA1LC_1RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_375_21 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1LE1RF_1RD0LB_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_375_22 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC1LF_0RB0LE_1LG0LA_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_375_23 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF1LD_1LE---_0LB0LG_1RA1LG_1LF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_375_24 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_1LC0RG_0RF0LD_---1RA_0LB0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;0] [1;1] 5000%N. Qed.
