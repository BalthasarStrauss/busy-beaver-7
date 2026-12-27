(* BEC7_332.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 332) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_332_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RD0RE_1RB1RG_0RB0LC_0LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_332_01 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD0LC_1LE1LG_1RF1LE_0RB0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_332_02 : ~halts (TM_from_str "1RB1LC_0LC---_1LD1RC_1RG0RE_1LF1RE_0LD0LF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RD1LC_1LG0LE_1RF1LE_0RD0RF_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_332_03 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LG_1LA0LC_1RC0RF_1RE0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat C F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_332_04 : ~halts (TM_from_str "1RB1LC_1LA0LC_0LB1RD_1LE---_1RF1LE_0RG0RF_0LA0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_332_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0RG_0LE0RB_1LF---_0RA1LG_0LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_332_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LD_---1LE_1LF1LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_332_07 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0RE_0LD1RB_0RG1RF_---0RE_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0LE_0RD1LB_0LG1LF_---0LE_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_332_08 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA1RB_1LA0RE_0RF1RD_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA1LB_1RA0LE_0LF1LD_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_332_09 : ~halts (TM_from_str "1RB1LD_0RC0RC_1RD0RF_1LE0LG_1LA0LD_1RC0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_332_10 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LD_1LA1LF_0RC0RB_0LG0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_332_11 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LD1LB_1LE0LD_1LA1LG_1RB0RF_---1LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_332_12 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RC_1LB0LE_1RF0LG_1RC1LF_0RF1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_332_13 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_1LA1LD_1LB1LE_0RG1RB_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_332_14 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RE_0LG1LC_0RC0LF_1LB0LF_1LF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_332_15 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RE_1LG1LC_0RC0LF_1LB0LF_0LF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_332_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1LB0LF_1LG1LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_332_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_0RF0LG_0LB0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_332_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1LB0LF_1LG1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_332_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LE0LE_1LB0LF_0LG1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_332_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_0RB1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_332_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1LF0LG_0RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_332_22 : ~halts (TM_from_str "1RB1LD_1RC1LF_1RD0RC_1LA1RE_---1RF_1LE0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_332_23 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LB1LE_0LF---_1RC0LA_1LB1RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_332_24 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LC0LD_---1LA_1RF0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_0RC0RD_---1RA_1LF0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
