(* BEC7_1183.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1183) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1183_00 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LC1RD_1LB0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LF_1RC1LD_1RB0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_1183_01 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LE_1RA0LC_1LA1LG_1RB0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F B [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1183_02 : ~halts (TM_from_str "1RB1LC_1LA0LE_0LD1LG_0RB1LD_1RF1LE_1RB0RF_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1183_03 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD---_0RE1LD_1LA1LF_1RG0LF_0RG1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1183_04 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD1LG_0RB1LD_1RF0LE_0RF1RB_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1183_05 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD1LG_0RB1LD_1RF0LE_0RF1RB_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1183_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LG_0LE0RA_1RF1LE_0RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1183_07 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LD_1RE1LD_---0LF_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=00 d1=11 *)
Lemma bec7_1183_08 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LC_1RE0LD_1RA1RF_0RF1RD_0LA---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C F F [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1183_09 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RD_1RF1RB_1RG0LF_0RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1183_10 : ~halts (TM_from_str "1RB1LC_1LC1LD_1LF1LA_1RE0LD_0RE0RB_0LG0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1183_11 : ~halts (TM_from_str "1RB1LC_1RC1LE_0LD0RF_0LE1LA_1LB0RG_1RB0RC_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E F C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1183_12 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RE1RD_1LA0RC_1LF---_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LB_1LE1LD_1RA0LC_1RF---_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1183_13 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RF_0LG0RE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1183_14 : ~halts (TM_from_str "1RB1LD_1LC1LF_---0LD_1RE1LA_1LB1LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1183_15 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RD_0RE0LA_1RF0LB_1LG1RE_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1LD0LD_0LE0RA_1LF0RB_1RG1LE_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1183_16 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_1LA1LC_0RC0RF_1LA---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1183_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD0RG_0LA1LE_0LD1RF_1RB1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1183_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LF_0LA1LE_0LG1RC_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_1183_19 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1LG_1RE0LA_1LF1RE_0LA0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD1RG_1LE0RA_1RF1LE_0RA0RF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1183_20 : ~halts (TM_from_str "1RB1LD_1RC0RD_1RD1LF_0LE0RB_0LF1LA_1LC0RG_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1183_21 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_1LB0LE_1LA0LD_1RC0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD1LF_1RB0RE_1RA0RD_1LC0LB_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1183_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---1LE_1RF0RF_1LA0LG_0LG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1183_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LC0LE_0RC0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1183_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0LE_1LF0LG_1RB0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
