(* BEC7_1691.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1691) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1691_00 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RE_1LC---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LE_1RC---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1691_01 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD1RC_1RE---_1LF0RE_0LF0LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD1LC_1LE---_1RF0LE_0RF0RG_0RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1691_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RD0RE_1RB0RG_1RB0LC_1RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1691_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LF_1RE0RD_1LC0RD_0LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1691_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_1RE1RC_0RF---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_1LE1LC_0LF---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1691_05 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LA_1RA1LE_---1LF_1LC0LG_1LF0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1691_06 : ~halts (TM_from_str "1RB1LC_1LC0RC_0RB1RD_1RB0LE_1LD1LF_1LD1LG_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E C B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1691_07 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD1LF_0LG1RE_0LA---_1RB1LF_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_1691_08 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1LD_0LE0RF_0LC---_0RG0RD_1LG0LC") c0.
Proof. solve_bec7_vm 1000%N 2%nat C F D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1691_09 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LA0LD_1RD0LE_0LA0LF_---1LA_1RA0RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat C G B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1691_10 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RA_0LE0RE_1RF1LE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LA_0RE0LE_1LF1RE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1691_11 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1LC_1LB1LE_0RC0LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1691_12 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD1LC_1RE0RD_0LA1LB_1RC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1691_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LC_1LF1RG_1LB---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1691_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0RE_1LA0LA_0LA0LF_1LE1LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1691_15 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RB_1LG1RE_0LF1LE_0RC0RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1691_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LA0RF_0LF1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1691_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF0LF_0RF1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1691_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1RD0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1691_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_0RC0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1691_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_1LA1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1691_21 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LG0LE_1LB0LF_0RB1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1691_22 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LG0LE_1LF0LB_1RC1LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1691_23 : ~halts (TM_from_str "1RB1LD_1RC1LF_1RD0RC_1LA1RE_---1RF_0LG0LG_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1691_24 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0RA0LE_0LF1RG_0RD---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.
