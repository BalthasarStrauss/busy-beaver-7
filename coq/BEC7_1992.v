(* BEC7_1992.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1992) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1992_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LA1LE_0LF1RA_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1992_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_0RG1LF_0LE---_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1992_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LG1LC_1LF1LA_1RC---_0RE1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1992_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LF_1RG1LE_0LF1RA_0LC1RD_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1992_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LE0RC_0LF0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1992_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE0LE_1LF0LD_1LG1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1992_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1RF1LE_0LF0LF_0RC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1992_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LG0LE_1LC0RA_0LE0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1992_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LA1LE_0LF0LC_0LG0LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1992_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE1LE_0LG1LF_0LA---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1992_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LG1LE_0LB1LF_0LA---_0LE1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1992_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_---1LE_1RD0LF_1LG0LE_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1992_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RE_0RC1LD_1RC0LF_1LG1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1992_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD---_0LE0RB_1RF1LE_1LA0LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1992_14 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD---_1LB1LG_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD---_1RB1RG_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1992_15 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0LE_0LA---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0RE_0RA---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1992_16 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RE_1LE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LE_1RE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1992_17 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0RG_1LE0RD_0LE0LA_---0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD0LG_1RE0LD_0RE0RA_---0LC_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1992_18 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0RG_1LE0RD_0LE0LA_1LC0RC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD0LG_1RE0LD_0RE0RA_1RC0LC_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E A [1] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1992_19 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1RC_0RE0LA_1LF1RE_0LD0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD1LC_0LE0RA_1RF1LE_0RD0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1992_20 : ~halts (TM_from_str "1RB1LB_1LA0RC_1RE0RD_---1RC_1LF1RB_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RA0LC_1LE0LD_---1LC_1RF1LB_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1992_21 : ~halts (TM_from_str "1RB1LB_1RC0LB_0RD1LF_1LE1RC_0LA---_1RE1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_0LD1RF_1RE1LC_0RA---_1LE1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1992_22 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_1RG1RE_1RF0LF_1RC1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_1LG1LE_1LF0RF_1LC1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1992_23 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD1RB_1RA1RE_1RG1LF_1LD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD1LB_1LA1LE_1LG1RF_1RD0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1992_24 : ~halts (TM_from_str "1RB1LC_0LA1LB_1LD0LB_1LE---_1RF1LD_0LB0RG_0RE0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D G F [1] [0] [0;1] [1;1] 5000%N. Qed.
