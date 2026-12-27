(* BEC7_1953.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1953) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1953_00 : ~halts (TM_from_str "1RB1LC_1LC1RB_---1LD_1LA0RE_1LG1RF_1RE1RD_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_---1RD_1RA0LE_1RG1LF_1LE1LD_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1953_01 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LE0RD_0RC1RC_0LG1LF_1LA1RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_1RE0LD_0LC1LC_0RG1RF_1RA1LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1953_02 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1LD_1LE1RG_1LA0LE_---0RA_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LF_1RA1RD_1RE1LG_1RA0RE_---0LA_1LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1953_03 : ~halts (TM_from_str "1RB1LC_1RC1LG_0RD1LA_1LB1LE_1RF0LE_0RF1RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1953_04 : ~halts (TM_from_str "1RB1LC_1RC1RC_0RD0RF_1RE---_0LC1RD_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LC_0LD0LF_1LE---_0RC1LD_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1953_05 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD0RE_1LA0RG_1LF1RE_0LA0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LD_0LD0LE_1RA0LG_1RF1LE_0RA0RF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1953_06 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA1RC_0RE0RF_---1LC_0RG1RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA1LC_0LE0LF_---1RC_0LG1LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1953_07 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RE1RD_1LA0RC_0RF---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LB_1LE1LD_1RA0LC_0LF---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1953_08 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_---0RF_1RG0RC_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1953_09 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_0LG0RF_1RF0LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1953_10 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LA1RC_---0LE_0LF1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1953_11 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LD0LC_1RE0RB_1LA1RF_0RG1RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1RD0RC_1LE0LB_1RA1LF_0LG1LE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1953_12 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA0RF_1LF1LE_0LB---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1953_13 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1LC_1LB1LE_0RC0RG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1953_14 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_0LF1LC_1LB1RD_---1LE_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1953_15 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LF1LE_0LB---_1LB0LG_0LG0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1953_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LF0LG_0RF1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1953_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_0RF0LG_0LD1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1953_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1RB0LF_1LG1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1953_19 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LE1LD_1LB0RC_1LA0RG_1RA0RB_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1953_20 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD1LC_0LA0RD_1LF---_1LD0LG_0LB1RD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1953_21 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1LC_0LA0RD_1LF---_1LC0LG_0LB1RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1953_22 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LE_0LC1LF_1RC0LA_0LG1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1953_23 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RB_1LE1RD_1LF0LE_0RC1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD1LB_1RE1LD_1RF0RE_0LC1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1953_24 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD1RD_0LA---_0LF0LB_1LA1LF_0RB0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
