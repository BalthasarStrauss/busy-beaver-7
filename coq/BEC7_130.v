(* BEC7_130.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 130) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_130_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_0LF1LG_1RD1LC_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_130_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LA0LF_0RB1LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_130_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_0RB1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_130_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RA0LE_1LB0LF_0LG1LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_130_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_1RB1LE_0RC0LF_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_130_05 : ~halts (TM_from_str "1RB1LD_1RC1LC_0LD1LF_0LA1RE_0LB---_1RG1LF_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_130_06 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_0LF0LE_0RD1RF_1LB0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_130_07 : ~halts (TM_from_str "1RB1LD_1RC1LF_1RD0RC_1LA1RE_---0RC_1LB0LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_130_08 : ~halts (TM_from_str "1RB1LD_1RC1LG_1RD0RC_0LE1RC_---0LF_1LA1RG_1LB0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_130_09 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA---_1RG1RE_1LF0RE_0LF0LD_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA---_1LG1LE_1RF0LE_0RF0RD_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_130_10 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0RC_1LF1LE_0LF---_1RG0LB_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_130_11 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LD0RB_1LE1LG_1LA0LC_1RA0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_130_12 : ~halts (TM_from_str "1RB1LE_0LC1LG_0LD0RC_1RE1LF_1RC1LE_---0LG_1RA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_130_13 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD0RG_1LA1LG_0LF---_1LC1LA_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_130_14 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RF0LD_0LE1LG_1LA0RC_---1RA_0LD1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_130_15 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LG0LB_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_130_16 : ~halts (TM_from_str "1RB1LE_1LC1RB_0RD0LC_0LB1LE_1RA0RF_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_0LD0RC_0RB1RE_1LA0LF_1LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_130_17 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LD0LC_1RA0LC_1RA0RF_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RD0RC_1LA0RC_1LA0LF_1LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_130_18 : ~halts (TM_from_str "1RB1LE_1LC1RE_1RD1LC_1LA0RD_0LA0LF_0LA0LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_130_19 : ~halts (TM_from_str "1RB1LE_1RC---_0LC1RD_0LE0LF_0LA1LD_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_130_20 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RC_0LE0LD_1RF0RG_1RE0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LC_0RE0RD_1LF0LG_1LE0LA_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_130_21 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RF_1LE0RD_0LE1LB_0LA---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0LF_1RE0LD_0RE1RB_0RA---_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_130_22 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD1RC_0LG0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_130_23 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0RC_0LA1LD_1LF1RD_0LG---_0LE1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_130_24 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD0LD_0RE1RD_1LF1LC_1LG---_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD0RD_0LE1LD_1RF1RC_1RG---_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
