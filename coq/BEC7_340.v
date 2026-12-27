(* BEC7_340.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 340) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_340_00 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD0LC_1LB0RE_1RF1LE_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD0RC_1RB0LE_1LF1RE_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_340_01 : ~halts (TM_from_str "1RB0LB_1LC0RA_0LC1LD_0LE0LG_1RF1LE_0RB0RF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_340_02 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD1LF_1LA1LE_---1LB_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_340_03 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1LD1LE_1RF0LE_0RF0RG_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_340_04 : ~halts (TM_from_str "1RB0LC_1LC1LA_1LD1LC_0LE---_1RF0LE_0RF0RG_1LB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_340_05 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RD1LC_1RE0RD_0RF0RE_0LG1LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D E [0] [1] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_340_06 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RD0LD_1RE1LG_0LF0RE_1RD1LB_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_340_07 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RB1LD_1LC0LA_0RG0RF_1RB1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_340_08 : ~halts (TM_from_str "1RB0LD_0LC1RF_---1LD_1LE0LA_1RB1LG_0RF0RE_0LB1RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_340_09 : ~halts (TM_from_str "1RB0LD_1LB0RC_0RB0RD_0LE1LF_1LA---_1RC1LG_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat G B C [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_340_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RC_0RA1RE_1LE0LF_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_340_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_1RC1RF_1LB1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_1LC1LF_1RB1LE_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_340_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RD_0RC1LE_0LA1LF_---0LG_1LB1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_340_13 : ~halts (TM_from_str "1RB0LE_0LB1LC_0LD1LC_1RE1LG_1RF0LF_1RB0RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_340_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB1LB_1LA0LG_0RB1RA_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_340_15 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_0LF0RE_1LG---_1RC1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_340_16 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RE1RB_0RB1RA_1LA1LF_1LA1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_340_17 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RE0LD_0LB1LA_1LG1RF_1LC0RF_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_340_18 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA0RD_1RC1RD_0LA1LC_1LD1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA0LD_1LC1LD_0RA1RC_1RD1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_340_19 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RA0LA_1RF1LF_0RG0LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_340_20 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RF_0LG1RA_1RA1LC_---1RD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_340_21 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LA0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_340_22 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1RC_0LE1LB_1RA---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_340_23 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RD1LD_0LE1LD_1RA0LF_1LB1LG_0RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_340_24 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0LE1LA_0LB---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.
