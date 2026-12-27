(* BEC7_1161.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1161) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1161_00 : ~halts (TM_from_str "1RB1LC_0LC---_1RD0LC_1LA0RE_0RG1RF_1LG0RA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1LD0RC_1RA0LE_0LG1LF_1RG0LA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1161_01 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LD_1RE1LD_---1LF_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1161_02 : ~halts (TM_from_str "1RB1LC_1LB1RA_1RD0LC_0LA0RE_0RF---_0LB0RG_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1LD0RC_0RA0LE_0LF---_0RB0LG_1LF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1161_03 : ~halts (TM_from_str "1RB1LC_1RC0LD_0RD1RF_1LA1RE_1RD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_0LD1LF_1RA1LE_1LD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1161_04 : ~halts (TM_from_str "1RB1LC_1RC1LE_0LD0RF_0LE1LA_1LB0RG_1RB0RC_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1161_05 : ~halts (TM_from_str "1RB1LD_0LC0RE_0LF0RD_1LA0LC_1LD0RB_1RD1LG_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1161_06 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LE0LD_0LC0RG_1LA1LE_0RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1161_07 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_0LG---_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1161_08 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RE0LD_0LC0RA_1RF1RG_0RG---_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1LE0RD_0RC0LA_1LF1LG_0LG---_1RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1161_09 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_0RC1LE_1LA---_1LB1LF_0RA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1161_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LC0LA_1LE1RF_0RG1RC_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1161_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1LF_0LA1RE_---0LC_0LD1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1161_12 : ~halts (TM_from_str "1RB1LD_1RC0RD_1RD1LF_0LE0RB_0LF1LA_1LC1RG_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_1161_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1RG_1LA0LD_1RF0RG_1LA---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD1LG_1RA0RD_1LF0LG_1RA---_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1161_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0LE_1LF1LG_1LB0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1161_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_0RA1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1161_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LE0LE_1LA0LF_---0LG_0RE1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1161_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1LF0LG_1LA---_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1161_18 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LG0LE_1RF0LB_1RC1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1161_19 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA0LD_1LE1LC_1RF1LG_1RB0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1161_20 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RF0LD_1LE1LG_1LA0LC_1RA0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1161_21 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RB_0LA0LF_0RD1LG_1LF1RE_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1161_22 : ~halts (TM_from_str "1RB1LE_0RC0RG_0RD0RB_1LD0LE_0LA1LF_0RC1LA_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1161_23 : ~halts (TM_from_str "1RB1LE_0RC1LC_0LD1RG_1LE---_1LA1LF_0LC0LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G C [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1161_24 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA---_0RB0LF_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
