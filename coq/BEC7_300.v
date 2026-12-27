(* BEC7_300.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 300) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_300_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RD1LB_1LA0RD_0LA1LD_1LE1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_300_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LE1LD_1RF1RA_1LA0LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_300_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0RG_1LE0LF_---0LF_1LA1LD_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_300_03 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LC1RD_1LB0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LA_1RC1LD_1RB0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_300_04 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE1LD_1RF0LA_0LB1RC_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_300_05 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RB1LD_1RE1LF_---0RF_1LC0LG_1LA1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_300_06 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RF_1RE0LG_0RE1RF_1RC1RA_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_300_07 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RE_0LE0LA_1LE0LF_1RC1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_300_08 : ~halts (TM_from_str "1RB1LG_0RC1LA_1RD---_1RE0RD_0RF0RE_1LA1RD_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RA_1LD---_1LE0LD_0LF0LE_1RA1LD_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_300_09 : ~halts (TM_from_str "1RB1LG_1LC---_1LD0LC_0RE1RA_0RF1RD_1LC1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1RD0RC_0LE1LA_0LF1LD_1RC1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_300_10 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_1LE0RD_1RF0RB_0RE0LG_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_300_11 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_1LD0LE_1RF1LE_1RB0RF_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_300_12 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LD1RD_0LA1LE_1RF0LE_0RF0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_300_13 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1LA0RD_1RF0RE_1LA1RB_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_---0RD_1RA0LD_1LF0LE_1RA1LB_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_300_14 : ~halts (TM_from_str "1RB1LG_1RC---_0LC1LD_0LG0LE_1RF0LE_0RF1RD_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_300_15 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB0LE_0LA1LD_1RF1LE_0RB0RF_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_300_16 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LF1LE_1RB1LE_1RD0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_300_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RC_1LE0RC_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_300_18 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_0LA1LC_0RF1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_300_19 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RF_---0LE_0LC1LB_1RG0RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_300_20 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LC0LD_0LF1LE_0RF1LF_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_300_21 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RG_1LE1RD_---0LF_1LA0LD_1LA1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_300_22 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD---_1LE1RD_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD---_1RE1LD_1LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_300_23 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_1LF1LE_0LG0RB_0RE1LB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_300_24 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LB0RD_1RE---_0RF1RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_0RB0LD_1LE---_0LF1LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
