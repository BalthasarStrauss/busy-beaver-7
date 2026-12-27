(* BEC7_254.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 254) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_254_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG1LD_1RB1LB_0RB1RA_1LA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_254_01 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RE_1LE0LA_0LA0RE_1RE1LG_1LF1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_254_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RB_1LE0RB_---0LA_0LE1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LB_1RE0LB_---0RA_0RE1RG_0RC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B F F (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_254_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1RE_1LA0LG_1LE0LD_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_254_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE1LD_0LF---_0RA1LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_254_05 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD---_0RE0RC_1LA0LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD---_0LE0LC_1RA0RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_254_06 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD0RA_0RF1RE_1RD0RE_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1RC_1LD0LA_0LF1LE_1LD0LE_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_254_07 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LD1LC_1LE1RE_1LA0LC_1LE0RB_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_254_08 : ~halts (TM_from_str "1RB0LG_0LC1LG_0RD0LB_0LE0RD_0RF1RA_1RD---_1LB0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_254_09 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD0RD_0LE---_0RG1LF_1RA0LG_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_254_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD1LD_1RB1LF_0RB1RA_0LE---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_254_11 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1LA_1RF1LC_1LE0LC_0RE0RF_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_254_12 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0LB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_254_13 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD1RF_1LE0RD_0LB1LE_1LA0LC_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_254_14 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RE1LD_0LB1RE_1LF---_1LG0RF_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_254_15 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LE1LD_0LC0LB_1LF0RG_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_254_16 : ~halts (TM_from_str "1RB0RA_0LC0RE_0LE0LD_1LC0LE_1LF0RG_1RA1LE_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_254_17 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LF1LD_1RE1LG_0LF1LB_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_254_18 : ~halts (TM_from_str "1RB0RA_0LC1LD_0RD1LD_0LE1LF_1RA1LG_1RA0LB_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_254_19 : ~halts (TM_from_str "1RB0RA_0LC1LE_1LF1LD_0RB0LE_0LC0RG_1RA1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_254_20 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RF1LD_0LE1LG_0LB1LF_1RA1LF_---0LF") c0.
Proof. solve_bec7_vm 1000%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_254_21 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RA1LD_0LE0LF_0LF---_0RB0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_254_22 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LD1LD_1LE1LF_0RB0LE_1LD1RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_254_23 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LG1LD_1LE1LF_1LF1LD_0RB0LF_1RD---") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_254_24 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LB0LF_0RA---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
