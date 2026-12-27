(* BEC7_1930.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1930) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG0LE_0RG0LF_1LA---_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE0RC_0LF0LG_1LF0LA_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LF1LE_---1LB_0LG1LG_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LF1LE_1LE0LA_0LE0LG_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LG1LE_0LB1LF_0LA---_0LE1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1LC0LE_1RF1LE_0RD0LA_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1930_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LA_0LG0LE_1LF1RC_0LD---_1RA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_0LG1LE_---0LF_1RF0LG_1LA0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD1RG_1LE---_1LE0LF_1LA1LE_1RC1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_09 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD0RF_0RE1RD_1LB---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD0LF_0LE1LD_1RB---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_10 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD---_0RE0RG_1LF1RE_0LA0LF_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD---_0LE0LG_1RF1LE_0RA0RF_0RC1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_11 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD---_1LE1RD_0LA0LE_0LA1RG_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD---_1RE1LD_0RA0RE_0RA1LG_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_12 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC1LA_1RE1LE_---0RF_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC1RA_1LE1RE_---0LF_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_13 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LD---_1LA0RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RD---_1RA0LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_14 : ~halts (TM_from_str "1RB1LA_1RC1RD_1RD1RC_0RE0RC_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1LD1LC_0LE0LC_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1930_15 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RC_1LG0LE_---0RF_0RG1RE_0LA0LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_16 : ~halts (TM_from_str "1RB1LB_1LC---_1RD0RA_1LE0RD_0LE0LF_1RF0RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1LD0LA_1RE0LD_0RE0RF_1LF0LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_17 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LC0LD_1RE1LG_1RF0RF_1RA1RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LB_0RC0RD_1LE1RG_1LF0LF_1LA1LF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1930_18 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RC_1RE0RG_1LF0RE_0LF0LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LC_1LE0LG_1RF0LE_0RF0RB_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1930_19 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RC_0LE---_1RF0LG_0LG1RC_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1930_20 : ~halts (TM_from_str "1RB1LC_0LA0LF_0LD0RC_1RE1LB_1RC1LE_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1930_21 : ~halts (TM_from_str "1RB1LC_0LC0RG_1RA1LD_1LE0LA_1LF---_0LC1LF_1LF0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1930_22 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RB_0LF0LG_1LG1LF_---1RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1930_23 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD---_1LA0LC_1RF1LE_0RG0RF_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1930_24 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD---_1RD1LE_0RB1LE_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
