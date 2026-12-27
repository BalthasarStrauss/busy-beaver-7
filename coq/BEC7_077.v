(* BEC7_077.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 77) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_077_00 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1RA_1LE0RC_0LE1LA_1RG---_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0LD1LA_1RE0LC_0RE1RA_1LG---_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_077_01 : ~halts (TM_from_str "1RB0LC_1LA0LG_0LD0RC_0RE---_0RF0RC_1LG1RE_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RG_0RD0LC_0LE---_0LF0LC_1RG1LE_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_077_02 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LG1RD_0RB1RE_0RF0RE_1RD---_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0RG1LD_0LB1LE_0LF0LE_1LD---_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D G G [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_077_03 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1LF_1LE0RG_0RE0LA_1LC1RE_1RA0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_077_04 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RC_1RA1RE_0RF1LA_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LC_1LA1LE_0LF1RA_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_077_05 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD---_1LA0RE_1RF0RD_1LF1LG_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD---_1RA0LE_1LF0LD_1RF1RG_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_077_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1LD_1LA1LD_0RB1RE_1LA1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_077_07 : ~halts (TM_from_str "1RB0LD_1LC1RA_1LA1RC_1RF1LE_1LD1LB_0LG0RF_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_077_08 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LC_0LE1LA_0LF---_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_077_09 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LC1RD_1LA0RE_1RF0RF_1LG0RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LA_0RC1LD_1RA0LE_1LF0LF_1RG0LE_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_077_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1LG_0LA1LC_1RC0RF_1LA0RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1RG_0RA1RC_1LC0LF_1RA0LB_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_077_11 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_1LG1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_077_12 : ~halts (TM_from_str "1RB0LE_0LC1RE_1LD1RC_---1LA_0LF1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_077_13 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0LF_1LA1LE_1RC1LD_1RG0LF_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_077_14 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RG_0RE1RD_1LF0LA_1LA0LA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LG_0LE1LD_1RF0RA_1RA0RA_1RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_077_15 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LB_1LA1RC_1LD0LA_0RC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RB_1RA1LC_1RD0RA_0LC1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_077_16 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LF_1LA1RC_1LD0LA_0RC0RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RF_1RA1LC_1RD0RA_0LC0LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_077_17 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD---_0LB0RD_1LG0LF_1LE---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_077_18 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LD1LC_1RA0RA_0LF1RA_0LG0LD_0LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=01 *)
Lemma bec7_077_19 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_0LC0LG_1LA0RC_0RB1RA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_077_20 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RB_1RF0LE_0LA1LC_---1RG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LB_1LF0RE_0RA1RC_---1LG_0RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_077_21 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD1RA_1LE1LD_1LA1LG_0RB1LB_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0101 *)
Lemma bec7_077_22 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LD_1LA1LE_1LD1LA_1RG1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RD_1RA1RE_1RD1RA_1LG1LB_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_077_23 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RE_0LF1LA_0RC0RE_0LB0LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LE_0RF1RA_0LC0LE_0RB0RD_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F D [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_077_24 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_0LF0LG_1LA0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
