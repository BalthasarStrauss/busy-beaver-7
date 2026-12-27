(* BEC7_1205.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1205) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1205_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1LD_0LE1RB_1LG0LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1205_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1LD_0LF0RE_1RB1LE_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1205_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LF_0LA1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1205_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RB_0RF0LE_1LA0LE_1LC0RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RD1LB_0LF0RE_1RA0RE_1RC0LG_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1205_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RB_1LF0LE_1LA0LD_1RC1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LB_1RF0RE_1RA0RD_1LC1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1205_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF0RA_1LG0RD_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1205_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RD_1LF---_0LG0RF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1205_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LE0LE_1RB0LF_0LG1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1205_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1LD0LF_---1LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1205_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RF0LE_1RF0LG_0LA1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1205_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF0RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1205_11 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_1RA0LE_0LD1RF_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1205_12 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LF1LE_1RD0LB_0RG---_1LB1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1205_13 : ~halts (TM_from_str "1RB1LD_1RC1RD_0LA0RC_0LF1LE_0RF1LG_---0LG_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1205_14 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LB1LD_1RA---_1RF0LE_0RF1LA_1LE0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1205_15 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LB_0RB1LG_1RF0LE_0RF0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1205_16 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0LF0LE_1RG---_0LG1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1205_17 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RC_1LA0LG_0LF1RF_0RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1205_18 : ~halts (TM_from_str "1RB1LE_0RC0RF_0RD0RB_1LD0LE_0LA1LE_1RG1LC_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1205_19 : ~halts (TM_from_str "1RB1LE_1LC1RA_---0LD_0RE0LG_1RF0RB_1RB1RD_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_---0RD_0LE0RG_1LF0LB_1LB1LD_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1205_20 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LG_1LA1RD_1LC0LF_0LA1LD_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1205_21 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LF0RB_1LA1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1205_22 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA0LE_1LG1RB_1LB0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1205_23 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA0LG_1LG0LF_1LB0LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1205_24 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1LG_0LF0LB_0LB---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
