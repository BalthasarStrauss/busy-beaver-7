(* BEC7_1082.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1082) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1082_00 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0LA0RF_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0RA0LF_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1082_01 : ~halts (TM_from_str "1RB0LA_0LC---_0RF1LD_1RE0LC_1LG1RC_1RD0RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LF1RD_1LE0RC_1RG1LC_1LD0LB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1082_02 : ~halts (TM_from_str "1RB0LA_0LC0LF_0RD1RC_1LE1RF_1LA0RA_---1RG_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RF_0LD1LC_1RE1LF_1RA0LA_---1LG_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1082_03 : ~halts (TM_from_str "1RB0LA_0LC1RD_---1LD_0LE0RG_1LF---_1LA0LG_0RD0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D G [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1082_04 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RA1LB_0RA0LE_---0LF_1RG1LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1082_05 : ~halts (TM_from_str "1RB0LA_0LC1RG_---0LD_0RE1LB_0LF1RD_1LA1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1082_06 : ~halts (TM_from_str "1RB0LA_0RC0RB_1LD1RD_1LE1RF_0LE0LA_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LB_1RD1LD_1RE1LF_0RE0RA_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E A [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1082_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1LF0RG_0RB1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1RF0LG_0LB1RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1082_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LB_0RG1RF_1LD0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RB_0LG1LF_1RD0RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1082_09 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RD_1LA0LB_1RF1RB_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LD_1RA0RB_1LF1LB_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1082_10 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RC_1RG1RE_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LC_1LG1LE_0RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1082_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0LG_1RB1RF_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0RG_1LB1LF_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1082_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF1RB_1RB1RF_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF1LB_1LB1LF_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1082_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1LG1RE_1RF0RC_1RB1RF_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1RG1LE_1LF0LC_1LB1LF_0LG0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1082_14 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LD1RC_0RB0LD_0LD0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1RD1LC_0LB0RD_0RD0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1082_15 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RG_0LE1RF_1LA0RA_1LF0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LG_0RE1LF_1RA0LA_1RF0RD_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1082_16 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_---1LE_1RC0LE_1RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_---1RE_1LC0RE_1LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1082_17 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD0RC_1RE1RC_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LF_1LD0LC_1LE1LC_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1082_18 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LE1LD_1LC---_0LF0LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1082_19 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1LC_1RE1LG_1RF---_0RB0RF_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C F B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1082_20 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1LD_1RE1LD_0LF0RE_0RB1LG_0LA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1082_21 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LG_1LE---_1RF1LE_0LB0RF_1RD1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1082_22 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_0RD1LE_0LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1082_23 : ~halts (TM_from_str "1RB0LC_1LC1LA_1LD1LC_1RE0LD_0RE0RF_1LB1RG_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1082_24 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RD1LC_1RE0RD_1LE0RF_0RE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
