(* BEC7_1207.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1207) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1207_00 : ~halts (TM_from_str "1RB1LG_0LC0RF_1RA1LD_1LE0LA_1RF0RA_1LB0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1207_01 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LF1LD_1RE1LD_0RB0RE_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1207_02 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD1RE_1LB1RD_---0RF_1RC0RA_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD1LE_1RB1LD_---0LF_1LC0LA_0LG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1207_03 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LD0RB_1RE0LG_---0RF_1LF1LD_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1207_04 : ~halts (TM_from_str "1RB1LG_0RC1LC_1RD1LF_0LE0RD_0LA1LA_1LC0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1207_05 : ~halts (TM_from_str "1RB1LG_1LB1RC_0LC1LD_0LG1RE_1RF1LE_1RC0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1207_06 : ~halts (TM_from_str "1RB1LG_1LB1RC_1RF1RD_0RE---_1RC0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_1LF1LD_0LE---_1LC0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1207_07 : ~halts (TM_from_str "1RB1LG_1LC---_0LG1LD_1RE1LD_1RF0RE_0LF1LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1207_08 : ~halts (TM_from_str "1RB1LG_1LC0LG_---0LD_1RE1LB_1RF1LE_0LD0RF_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1207_09 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_1LD1LE_1RF0LE_0RF1RB_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1207_10 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA---_0RD1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1207_11 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0RA---_0LA1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1207_12 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RF0RD_1LB0LE_0LF0LE_1LD0RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1207_13 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE1RD_1RC0RB_1LF1RE_---0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1207_14 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LG0RD_0LB1LA_1RF1LE_0RD0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1207_15 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RD0LC_0RE0RD_1RF1RD_1LA0LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_1LD0RC_0LE0LD_1LF1LD_1RA0RA_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1207_16 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LB_1RE1LC_1RB0RE_0RA0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1207_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LE1RE_---1RF_1LG0RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1207_18 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LB_0RC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1207_19 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_1RE1LE_1RC0LF_1LA1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1207_20 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RB_1LE0LD_1LF1LD_1LA0RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LB_1RE0RD_1RF1RD_1RA0LB_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1207_21 : ~halts (TM_from_str "1RB1RA_0LC---_1RC0RD_1LE1RD_1LF0LE_1RG0LF_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC---_1LC0LD_1RE1LD_1RF0RE_1LG0RF_0LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1207_22 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD1RF_1LB0RG_0LB0RG_---0LA_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RE_1RD1LF_1RB0LG_0RB0LG_---0RA_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1207_23 : ~halts (TM_from_str "1RB1RA_0RC1RA_1LD0RB_0LD0LE_1RF1LE_1LE0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LA_1RD0LB_0RD0RE_1LF1RE_1RE0LG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1207_24 : ~halts (TM_from_str "1RB1RA_0RC1RA_1LD0RC_0LD0LE_1RF1LE_1LE1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LA_1RD0LC_0RD0RE_1LF1RE_1RE1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
