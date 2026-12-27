(* BEC7_1033.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1033) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1033_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1RB0LF_1LG1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1033_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---0RD_1LE1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1033_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_0RC0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1033_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1LF0LG_1LA0RC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1033_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_1LA0LF_---1LE_0LB1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1033_05 : ~halts (TM_from_str "1RB1LE_0LB0LC_1RD1LG_1RE0RD_0LA1LF_1RD1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1033_06 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RD0LB_1LA1RD_1LC0RF_1RE1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LB_1LD0RB_1RA1LD_1RC0LF_1LE1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1033_07 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_0LE0RD_0RA0LF_1RB0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1033_08 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_1LF0LE_0RG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1033_09 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LC_0LA0RD_1LF1LD_1RC0LG_0LF0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1033_10 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RG_1LA---_1LF1RC_0LA0LE_1RA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1033_11 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0RB_1RC0LG_---1LF_1LB0LD_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1033_12 : ~halts (TM_from_str "1RB1LE_1LC---_1RA1LD_1LC0LB_1RF0LE_0RF0RG_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1033_13 : ~halts (TM_from_str "1RB1LE_1LC0LD_1LE1LD_0LB0RG_1RF1LE_1RB0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1033_14 : ~halts (TM_from_str "1RB1LE_1LC1RA_1LD0LC_0RE0LA_---0RF_1RG0LC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1RD0RC_0LE0RA_---0LF_1LG0RC_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1033_15 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RG_1LE0RC_1RA0LF_0LE1LD_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1LD1LG_1RE0LC_1LA0RF_0RE1RD_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1033_16 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1LD_0LE1RE_0LA1LF_---1RG_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1033_17 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RF_1LE1LF_1LG1LD_0LA0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1033_18 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RG_0LG0LA_0LF1LE_1LB---_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1033_19 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RB_1LA1RA_0LD0LF_0RC0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1033_20 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB1RD_0LF1RF_0LA1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1033_21 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_1RB1RE_1LF0LG_1RB0LA_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1033_22 : ~halts (TM_from_str "1RB1LE_1RC1LF_0LD0RC_1RB1LA_1LA0LF_1LB1RG_---0LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1033_23 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LD_1RE0LB_1LF1RB_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1033_24 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1LA_1RE1LD_1LC1LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.
