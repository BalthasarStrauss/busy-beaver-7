(* BEC7_1318.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1318) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1318_00 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RG_0RA0LE_0LD1LC_0RB1RD_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LG_0LA0RE_0RD1RC_0LB1LD_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1318_01 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RG_0LD0LE_1RA1LE_1RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LG_0RD0RE_1LA1RE_1LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_1318_02 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD---_1RF0LE_1LD1LE_1RF0RG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD---_1LF0RE_1RD1RE_1LF0LG_1LA1LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat F D (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1318_03 : ~halts (TM_from_str "1RB0RF_1RC0RD_1RD1LG_0LE0RB_0LG1LF_---1LD_1LC0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1318_04 : ~halts (TM_from_str "1RB0RG_0LB1RC_0RD1RF_1LE1RD_0LE1LA_1LE---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1LC_0LD1LF_1RE1LD_0RE1RA_1RE---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1318_05 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RE1LD_1LC---_1LA0LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1318_06 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LD1RC_1LE0LD_0RE1RF_0RA0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LC_1RD1LC_1RE0RD_0LE1LF_0LA0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1318_07 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1LE_1LB1RD_0RF1RG_---1RA_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD1RE_1RB1LD_0LF1LG_---1LA_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1318_08 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RC_0LE0LD_1RA0RC_---0RG_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD1LC_0RE0RD_1LA0LC_---0LG_1LC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1318_09 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD---_1LE0RA_0RF0LE_1LD1LA_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD---_1RE0LA_0LF0RE_1RD1RA_0LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1318_10 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD0RF_1LE0RD_1RB0LE_1LA---_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD0LF_1RE0LD_1LB0RE_1RA---_1LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1318_11 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1RF_1LE0RE_1RB0LE_1LG---_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD1LF_1RE0LE_1LB0RE_1RG---_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1318_12 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LA1RC_0RE0RG_0LF---_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RA1LC_0LE0LG_0RF---_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1318_13 : ~halts (TM_from_str "1RB0RG_0RC1RG_0RD---_1LE1RA_1LF1RE_0RD0LF_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_0LD---_1RE1LA_1RF1LE_0LD0RF_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1318_14 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RD0LC_0RE1RA_1RE0RF_1LB1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_1LD0RC_0LE1LA_1LE0LF_1RB1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1318_15 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_0LC1RF_1LB0RD_1RE---_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE0RD_0RC1LF_1RB0LD_1LE---_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1318_16 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_1LE0LD_0RB---_0LB1RA_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_1RE0RD_0LB---_0RB1LA_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_1318_17 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LE0LD_1LB---_1RF0LE_0RF0RA_1RF0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1318_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LE0RE_1LB1RF_---0RA_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RE0LE_1RB1LF_---0LA_1RD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1318_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD1RC_1LE0RC_0LE0LF_1RA1RD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD1LC_1RE0LC_0RE0RF_1LA1LD_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1318_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RE0LD_1LB0LE_1LF0LF_1RA1LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1318_21 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LC_0RA1LF_0RG---_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RC_0LA1RF_0LG---_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1318_22 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1RE_0RA1LF_0RD0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1LE_0LA1RF_0LD0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1318_23 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0LF0RA_0LB0RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0RF0LA_0RB0LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1318_24 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1RA0RF_1LE---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1LA0LF_1RE---_0RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
