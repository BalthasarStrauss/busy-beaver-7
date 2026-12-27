(* BEC7_1816.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1816) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1816_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA0RB_1RA1LE_0LA1LF_0RD0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1816_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LE_1LC0LF_1LA---_1RG1LF_1RF0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1816_02 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RA1LD_1LC0LB_1RF0LE_0RF1RB_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1816_03 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RC_0LD0RA_1LF0RB_1LB1RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0LC_0RD0LA_1RF0LB_1RB1LE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1816_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1RD_0LE1RF_0LA1LD_---1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1816_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD1RA_1LD0LB_1RF0LE_0RF1RG_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1816_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0RC_0LF0LF_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1816_07 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD0RA_0LG0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1816_08 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE1LF_1RA---_1LA0LG_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1816_09 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LD_0LE1LD_1RA0LA_1LE1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1816_10 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RG1LD_0LE0LF_0RF---_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1816_11 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1RC_1LE1LB_1LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1816_12 : ~halts (TM_from_str "1RB1LF_0LC1RE_0LD0RC_0RE1LA_1RC1LE_1RE0LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1816_13 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RB_1RE1RB_1LF1LG_0LA0LF_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1816_14 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RE_1LC---_0LG1LF_1LA1RB_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1816_15 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_0RF1LC_1LA0LG_1LF1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1816_16 : ~halts (TM_from_str "1RB1LF_1LC0LF_0LD0RC_1RE1LB_1RC1LE_0LG0LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1816_17 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_0LB1RF_0RG0RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_0RB1LF_0LG0LD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1816_18 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LB1RD_1RC0RE_1RD0RG_1LA0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1RB1LD_1LC0LE_1LD0LG_1RA0RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1816_19 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RC_0LE0RB_0LA1LE_1RG0LG_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E C D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1816_20 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LC1LD_0LF1LE_1RB1RG_0LA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1816_21 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LF1LE_1RD0LF_1LA0LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1816_22 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LF_1RE1RB_0LC0LF_1LA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1816_23 : ~halts (TM_from_str "1RB1LF_1RC1RA_0LD0RD_1RA1LE_1RC0LE_0RG1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LA_0RD0LD_1LA1RE_1LC0RE_0LG1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1816_24 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE0LE_0LF1RG_1RC---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
