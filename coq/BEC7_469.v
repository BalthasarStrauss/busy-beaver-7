(* BEC7_469.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 469) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_469_00 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LD1RC_---1LA_0RG1RF_1RG0RD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RD1LC_---1RA_0LG1LF_1LG0LD_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_469_01 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RG0LD_0RE1LC_1LA1RE_0RC0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LF_1LG0RD_0LE1RC_1RA1LE_0LC0LF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_469_02 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RG_1LE1RD_0RF0LE_0LD1RB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LG_1RE1LD_0LF0RE_0RD1LB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_469_03 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_1LG0RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_1RG0LD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_469_04 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RE_0RG1RF_1LB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LE_0LG1LF_1RB0RD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_469_05 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_0RG1RF_1RB0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LB_0LG1LF_1LB0RC_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_469_06 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RG_1RB1LF_---1RG_0RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LG_1LB1RF_---1LG_0LE1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_469_07 : ~halts (TM_from_str "1RB0LA_0RC1RG_0RD0RF_1LE0LA_0LF---_1LA1LB_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0LD0LF_1RE0RA_0RF---_1RA1RB_0LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_469_08 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LE1LA_1RE0RB_1RF1RD_0LC0RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RE1RA_1LE0LB_1LF1LD_0RC0LG_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_469_09 : ~halts (TM_from_str "1RB0LA_1LC0RE_---0RD_0RG1LE_1LA1RF_1LG1RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_---0LD_0LG1RE_1RA1LF_1RG1LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_469_10 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RD0LC_0RE0RF_0LB0RB_1LA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_1LD0RC_0LE0LF_0RB0LB_1RA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_469_11 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RC_0LE0RE_0LF1RB_0RG1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_469_12 : ~halts (TM_from_str "1RB0LA_1RC1LC_1RD0RC_0LE1RF_---0LB_1LG0RE_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_469_13 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RE1LD_1LC0LG_1RA1LF_1LB1RB_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_469_14 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_1LB0RF_1RA1LF_---1LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_469_15 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RF1LA_---0RE_1LC0LE_1RG0RF_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1LF1RA_---0LE_1RC0RE_1LG0LF_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_469_16 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RD0LC_1RE0RE_1LA1RF_0RD---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_0LD0RC_1LE0LE_1RA1LF_0LD---_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_469_17 : ~halts (TM_from_str "1RB0LC_0LC1RB_0LA1RD_1LD1LE_1LA0RF_1RE1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LB_0RA1LD_1RD1RE_1RA0LF_1LE1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_469_18 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1LE1LF_1LA1LF_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_469_19 : ~halts (TM_from_str "1RB0LC_1LC---_1RD1LC_1LG1LE_1RF0LE_0RF0RD_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_469_20 : ~halts (TM_from_str "1RB0LC_1RC0LF_1RD1RA_1RE---_1LB0RG_0LB1LE_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RF_1LD1LA_1LE---_1RB0LG_0RB1RE_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_469_21 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD1LE_1RE---_1RF0RG_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD1RE_1LE---_1LF0LG_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_469_22 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LF0LD_1LA0RD_0RB0LD_1LG---_1RD0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_469_23 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD0RC_1LA1RA_0RF---_1LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_469_24 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RE_1LE0LA_0RB0LA_1LD1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LE_1RE0RA_0LB0RA_1RD1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
