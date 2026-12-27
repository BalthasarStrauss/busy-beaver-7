(* BEC7_1133.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1133) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1133_00 : ~halts (TM_from_str "1RB0LD_1LC1LA_0LB1LA_1RE0LG_1RF1LE_1RC0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1133_01 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RA_1LF0RE_1RD0RE_0RC0LG_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LA_1RF0LE_1LD0LE_0LC0RG_0RF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1133_02 : ~halts (TM_from_str "1RB0LD_1RC0LE_0LA0RF_0LG1LE_1LB0LE_0RC1LC_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1133_03 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RD_0RC1LE_1LA0LG_1LB0LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1133_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD0RC_1RF1LE_1LD0LA_1RG0RF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1133_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RF1LF_---1RB_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LF1RF_---1LB_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1133_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RF1LF_---1RB_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LF1RF_---1LB_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1133_07 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_1RF1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1133_08 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RE1LD_0RE1LA_1RF0LF_1LB0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1133_09 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1LC_0LA0RD_1LF0RG_1RC0LB_---0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1133_10 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RF0LD_0LE1LB_0RF0LD_1RA1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LF0RD_0RE1RB_0LF0RD_1LA1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1133_11 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RE0LD_0LC1LB_1RF0RD_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LE0RD_0RC1RB_1LF0LD_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1133_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0LC_1LE---_1LA1LF_0RC1LD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1133_13 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LE_0RD0LF_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1133_14 : ~halts (TM_from_str "1RB0LE_1RC1LG_1RD1RC_1LA0RC_0LF1LD_---0LE_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RG_1LD1LC_1RA0LC_0RF1RD_---0RE_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1133_15 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RG_1RF0LE_0LA1LC_---1RB_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LG_1LF0RE_0RA1RC_---1LB_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1133_16 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RA0LD_1LB1LF_0RB1LG_1LA1RG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1133_17 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_0LE0RD_1LB---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1133_18 : ~halts (TM_from_str "1RB0LF_0LC1LC_1RD1LC_1RE0RD_0LF0RD_1LA1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1133_19 : ~halts (TM_from_str "1RB0LF_0LC1RE_---0LD_1LA1LD_1LA0RE_0LD1LG_1RD0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1133_20 : ~halts (TM_from_str "1RB0LF_0RC0RB_1RD1RG_1LE1RD_0LF0LE_1RA1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_1LD1LG_1RE1LD_0RF0RE_1LA1RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1133_21 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD0RC_0RE1LA_1RC1LE_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_1133_22 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD1LE_0RB0LF_1LC0RE_0LA1LG_0LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1133_23 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG1LD_1RE1LB_0RB1RA_1LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1133_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LG0LF_0RE---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
