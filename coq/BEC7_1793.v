(* BEC7_1793.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1793) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1793_00 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RD1LC_1RE0RD_0LA1LB_1LE1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1793_01 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LE1LD_0LE---_1LF0LC_1LA1RG_1RB0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_1793_02 : ~halts (TM_from_str "1RB1LF_0LC1LA_1RD1LB_1RD0RE_1LB0RE_1LB0LG_0LE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1793_03 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RB_0LD0LE_1LE1RA_0LA0LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1793_04 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1RE0LG_0LF1LC_1LA1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1793_05 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_1RC1LC_1LA1RG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1793_06 : ~halts (TM_from_str "1RB1LF_0RC1RD_1RD1RG_1RE1RB_1LF1RE_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1LD1LG_1LE1LB_1RF1LE_0RA0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1793_07 : ~halts (TM_from_str "1RB1LF_1LB1LC_0RD1RE_1LA0RC_1RD0LG_---1LD_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1793_08 : ~halts (TM_from_str "1RB1LF_1LB1LC_1RD1LC_1RE0RD_0LF1LG_0LA1LE_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1793_09 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_0LB0RA_1RA1LA_1LC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1793_10 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LB1RD_1RC0RE_1RD0RE_1LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1RB1LD_1LC0LE_1LD0LE_1RA0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1793_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RD1LC_1LA0RD_0LA1LD_0LA0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1793_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RE_0RB1RE_1LA1RG_0LF1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LB_0RD0LE_0LB1LE_1RA1LG_0RF1RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1793_13 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RA_1LG1LE_1RD0LF_1LA0LD_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1793_14 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0LE_1RG1LE_0LC0RA_1LA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1793_15 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RE_0RA1LE_1LG0LA_1LA0RC_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1793_16 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0LA_0LE0RC_1LA---_1LE0LG_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1793_17 : ~halts (TM_from_str "1RB1LG_0LB1RC_1LD---_1RE1LD_1RF0RE_0LG0RB_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1793_18 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD0RC_0LD1LE_0LG1LF_1RC1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_1793_19 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LD_0LE1LD_1RF0LA_1RB1LC_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1793_20 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0RB0LE_1LF1RG_1RB---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1793_21 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LA1LE_0LF---_1RA0LC_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1793_22 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RD1LC_0LE0RD_0RF1LF_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=10 *)
Lemma bec7_1793_23 : ~halts (TM_from_str "1RB1LG_0RC0LG_0LD1RC_1LE0RB_1LB0LF_1LE---_1LA0LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat E C C [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1793_24 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD---_1LE1RG_1LF0LE_0RB1LE_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD---_1RE1LG_1RF0RE_0LB1RE_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.
