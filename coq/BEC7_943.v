(* BEC7_943.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 943) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_943_00 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD---_1LE0RD_0LE1LA_0RG1LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0RD---_1RE0LD_0RE1RA_0LG1RG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_943_01 : ~halts (TM_from_str "1RB1RD_1RC1RF_0RD---_1LE0RD_0LE1LA_0RG1RC_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0LD---_1RE0LD_0RE1RA_0LG1LC_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_943_02 : ~halts (TM_from_str "1RB1RE_0LC0RB_1RA1RD_0LE1LG_0LF1LE_1RA0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_943_03 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1RG_0RA1LF_1LF1RE_0LD0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD1LG_0LA1RF_1RF1LE_0RD0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_943_04 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD1RA_1LA0LD_0RG1RF_1LD1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RC_1RD1LA_1RA0RD_0LG1LF_1RD1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_943_05 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_1RA0RG_0RF1LE_0LD1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_1LA0LG_0LF1RE_0RD1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_943_06 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA0LG_0RE0LF_1RA1RD_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_943_07 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD1LC_1LA---_1RG1LF_1LE0LE_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_943_08 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RB_0RF1LE_---1RG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LB_0LF1RE_---1LG_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_943_09 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RB_0RF1RG_---1RG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LB_0LF1LG_---1LG_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_943_10 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA1RE_0RF0LG_1RD0RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA1LE_0LF0RG_1LD0LE_---1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_943_11 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RC_1LE---_1RG0LF_1LE1LF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0LC_1RE---_1LG0RF_1RE1RF_0RA0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A F (@nil Sym) (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_943_12 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LB0RG_1LA1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_1RB0LG_1RA1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_943_13 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD---_0LD1LA_1LD0RE_0RG1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD---_0RD1RA_1RD0LE_0LG1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_943_14 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RF_0LD0LA_1LD0RE_1LA1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0LF_0RD0RA_1RD0LE_1RA1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_943_15 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RA0RD_1LE1RD_1LC0LE_0RB0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1LA0LD_1RE1LD_1RC0RE_0LB0LB_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_943_16 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RE0RD_1LA1RD_1LA---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LC_1LE0LD_1RA1LD_1RA---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_943_17 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RA0RD_1LE1RD_1LC0LE_0RB0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LG_1LA0LD_1RE1LD_1RC0RE_0LB0RE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_943_18 : ~halts (TM_from_str "1RB1RF_0RC0RF_1RD---_1RE0LD_0LB0LF_1LG0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LF_1LD---_1LE0RD_0RB0RF_1RG0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_943_19 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE1RE_1RB0LE_0LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE1LE_1LB0RE_0RD0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_943_20 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD1LA_1LE0LB_0LE0LA_0RG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LC_1LD1RA_1RE0RB_0RE0RA_0LG---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_943_21 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0RE---_1LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0LE---_1RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_943_22 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1LE1RG_0LE0LA_1LE0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1RE1LG_0RE0RA_1RE0LF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_943_23 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD1RA_1LE1RB_1RB0LE_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD1LA_1RE1LB_1LB0RE_0RC0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_943_24 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LB1RD_1LB0LD_---0RF_1LG0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LE_1RB1LD_1RB0RD_---0LF_1RG0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
