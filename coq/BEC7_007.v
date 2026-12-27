(* BEC7_007.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 7) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_007_00 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LD1LB_1LE---_1RF0LG_1LA0RF_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_007_01 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF1LD_1LE0RC_1LC---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_007_02 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0LE1LA_0LF---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_007_03 : ~halts (TM_from_str "1RB0LF_0LC1RF_0RD0RC_1LE0LG_1LA---_1RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_007_04 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LC1LA_1RF0RE_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_007_05 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LE1LA_1RF---_1LB0RF_0RD0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_007_06 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LF0RD_1RE1LD_0RB0RE_0LA1RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_007_07 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RA_1LE---_1LF1RE_0LG0LF_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD0LA_1RE---_1RF1LE_0RG0RF_0LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_007_08 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RA_1RE---_1LF1RE_0LG0LF_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD0LA_1LE---_1RF1LE_0RG0RF_0LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_007_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD1LC_1RA1LF_0RB1RA_---1RE_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_007_10 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_1LE0LB_1LA1LE_1LA0RF_0LE1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_007_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0RC_1RF0LE_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_007_12 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_0RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_007_13 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_1LD0LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_007_14 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE0LD_0RB1LE_1RA0LF_1LC0LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_007_15 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1RE1LB_0LF1LE_0LG---_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_007_16 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1LD_1LE0LG_1LF1LD_0RB0RD_1RB0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_007_17 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD---_0LE0RG_1LF0LB_1LG0LB_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_007_18 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD0LB_1RE0RG_1LF0RA_0LB1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD0RB_1LE0LG_1RF0LA_0RB1RB_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_007_19 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD0LD_1LC0LE_1LF0LF_1RA1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_007_20 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1RF_1LE0RG_1RB0LE_0LA0RD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1LF_1RE0LG_1LB0RE_0RA0LD_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_007_21 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0LB0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_007_22 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RD1LB_1RB0LE_1LF---_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_007_23 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LE0LD_0RB0LF_0LF---_1LG0RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_007_24 : ~halts (TM_from_str "1RB0RA_1LC1RD_0LE1LA_0RB0RD_0RA0LF_0LE0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LD_0RE1RA_0LB0LD_0LA0RF_0RE0RG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.
