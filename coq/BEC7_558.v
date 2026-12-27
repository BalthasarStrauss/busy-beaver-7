(* BEC7_558.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 558) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_558_00 : ~halts (TM_from_str "1RB0LD_1RC1RC_1RD0RF_0LE0LG_0RA1LE_1RC1RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LC_1LD0LF_0RE0RG_0LA1RE_1LC1LA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_558_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_0LG1LE_1LA0RB_1RC1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LB_0RG1RE_1RA0LB_1LC1LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_558_02 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LD0LF_1LG1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_558_03 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_0LG0LF_1RA0RA_0LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_558_04 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD1LC_0LE0RD_0RA0LF_1LG---_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_558_05 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1LG_0LA0RD_1LB---_0LC0LF_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_558_06 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LA0RD_1RC1RD_0LA1LF_0LG---_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_1RA0LD_1LC1LD_0RA1RF_0RG---_0LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_558_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA0LD_1LE---_1LA1LE_0RB1RG_1RE0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_558_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1LE1LB_1LA1LE_0RB1RA_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_558_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1RA1LB_1LA1LE_0RB1RA_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_558_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1RE1LB_1LA1LE_0RB1RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_558_11 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA1LD_1RC1LB_1LA1LF_1LA---_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_558_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RB1LC_---1RA_1RG1LF_1LE1LA_0RF0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_558_13 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD0RC_1RE0LF_---1RC_0LG1LA_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_558_14 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RB_1LE0LD_1LF1LA_1RG1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD1LB_1RE0RD_1RF1RA_1LG1LF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_558_15 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RB_1RF0LE_0LA1LC_---1RG_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LB_1LF0RE_0RA1RC_---1LG_1LC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_558_16 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LC_1LA0LB_1LC1RF_1RE---_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RC_1RA0RB_1RC1LF_1LE---_0LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_558_17 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_0RB1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_558_18 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF0LB_1LA0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_558_19 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RE0LE_1LF1RC_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_558_20 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1LF0RD_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_558_21 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RC_1LA0RC_0LA1LD_1RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LC_1RA0LC_0RA1RD_1LA0LG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_558_22 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RB_0LF0LE_0LA1LC_0RB---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LB_0RF0RE_0RA1RC_0LB---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_558_23 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA0RF_0LB1LD_1RD1RF_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD---_1RA0LF_0RB1RD_1LD1LF_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_558_24 : ~halts (TM_from_str "1RB0LF_0LB0LC_1RD1LC_1RA1RE_---0RF_1RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0RC_1LD1RC_1LA1LE_---0LF_1LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
