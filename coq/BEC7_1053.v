(* BEC7_1053.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1053) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1053_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD0RC_0RA0LE_0LA1LE_0RG1LD_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E C B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1053_01 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD---_1LE0RD_0LE0LA_---0RG_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD---_1RE0LD_0RE0RA_---0LG_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1053_02 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1RC_1LE0RC_0RA0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD1LC_1RE0LC_0LA0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1053_03 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD---_1RE1RD_1LA0RG_0RE0LB_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD---_1LE1LD_1RA0LG_0LE0RB_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1053_04 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RG_1LE1RB_1LF1RE_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD1LG_1RE1LB_1RF1LE_0RA0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1053_05 : ~halts (TM_from_str "1RB1LB_1RC1LB_1RD0RE_1LA---_0RF1RE_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RB_1LD0LE_1RA---_0LF1LE_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1053_06 : ~halts (TM_from_str "1RB1LC_0LA0LB_0RD0RE_1RF1RE_0RC0LG_1LB1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0LD0LE_1LF1LE_0LC0RG_1RB1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1053_07 : ~halts (TM_from_str "1RB1LC_0LA1RA_0LD0LG_1LE1LG_1RF0LE_0RF0RA_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1053_08 : ~halts (TM_from_str "1RB1LC_0LA1RB_1LA0RD_1RE1RC_0RF---_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LB_1RA0LD_1LE1LC_0LF---_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1053_09 : ~halts (TM_from_str "1RB1LC_0LC1RD_---1LA_1LE0RE_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_---1RA_1RE0LE_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1053_10 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LC_1LG1RE_1RF0RE_0LB1RB_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1053_11 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0RG_1LA0LC_1RF1LE_1RD0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1053_12 : ~halts (TM_from_str "1RB1LC_1LA0LE_0LD0LG_0RB1LD_1RF1LE_1RB0RF_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1053_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LC_---1RE_1RF0RE_1LG0RD_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RC_---1LE_1LF0LE_1RG0LD_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1053_14 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD---_1RE1LD_1LB1RB_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1053_15 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LG_0LE---_1RF1LE_0RB0RF_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1053_16 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LD_0LE1LD_1LF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1053_17 : ~halts (TM_from_str "1RB1LC_1RC0LD_0RD0RF_1LA1RE_1RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_0LD0LF_1RA1LE_1LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1053_18 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RB1RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LB1LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1053_19 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LA1RD_1RC1RE_---1RF_1LF0LG_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1053_20 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LE0LD_0LC0RA_1LA1LG_0RB0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1053_21 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_---0RF_1RG0LB_0LC1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1053_22 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RE1RA_1LB1RD_0RF1RC_0RG1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RB_0LE1LA_1RB1LD_0LF1LC_0LG1LE_1RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1053_23 : ~halts (TM_from_str "1RB1LD_1LC0LB_1RA0LB_1RG0RE_1RD1RF_0RD---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RB_1LA0RB_1LG0LE_1LD1LF_0LD---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1053_24 : ~halts (TM_from_str "1RB1LD_1LC1LE_0LG0LD_1LA0LD_0LG1RF_1RE0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D F E [0] [1] [0;1] [1;1] 5000%N. Qed.
