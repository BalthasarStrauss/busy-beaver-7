(* BEC7_663.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 663) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_663_00 : ~halts (TM_from_str "1RB0LA_0LC1RD_---1LD_0LE0RG_1RD1LF_1LA0LB_0RD1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_663_01 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RE_1LA0RE_1RG1RF_1RG0RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LE_1RA0LE_1LG1LF_1LG0LD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_663_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1RB0RF_---1LG_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1LB0LF_---1RG_0LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_663_03 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RF_0LG0RD_---1LE_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LF_0RG0LD_---1RE_1RB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_663_04 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RG_---1RF_1RB0LD_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LG_---1LF_1LB0RD_0LG0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_663_05 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RE_1RB1LF_1LG1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LE_1LB1RF_1RG1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_663_06 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RF0LD_1LA1RG_0RC0RE_1RA0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RE_1LF0RD_1RA1LG_0LC0LE_1LA0LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_663_07 : ~halts (TM_from_str "1RB0LA_1LC1LD_1RG1LA_1RD1RE_---0RF_0RG0RB_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_1LG1RA_1LD1LE_---0LF_0LG0LB_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_663_08 : ~halts (TM_from_str "1RB0LA_1RC0RC_1LD0RG_1LF0LE_---1LF_1LA1RF_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LC_1RD0LG_1RF0RE_---1RF_1RA1LF_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_663_09 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LD1RE_1LE0RD_1LA0RF_0RG---_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_0RD1LE_1RE0LD_1RA0LF_0LG---_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_663_10 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0LC_1LA0RE_1LB0RG_1LC1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LF_1LD0RC_1RA0LE_1RB0LG_1RC1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_663_11 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD1LA_1RE0LD_0RE1RF_1LC0RG_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_663_12 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RC_0RE1RG_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD0LC_0LE1LG_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_663_13 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD1LB_1RE1LF_0RB0RD_1LG---_1RA0LF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat B B (@nil Sym) (@nil Sym) [0;1;0] [0;1;1] [1;0;0] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_663_14 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0LG_1RE1LD_1LA0RE_0LE1LD_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_663_15 : ~halts (TM_from_str "1RB0LC_1LA0LG_1LD0RE_1RA---_0RF0RE_1LG1RE_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RG_1RD0LE_1LA---_0LF0LE_1RG1LE_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_663_16 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_1LA1LG_0RF0LE_1RA0RE_0LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_663_17 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LC0LA_1RB1LD_1RG1LF_1LE---_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_663_18 : ~halts (TM_from_str "1RB0LD_1LC1RF_---1LD_0LE1LG_1LA1LE_1LA0RF_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_663_19 : ~halts (TM_from_str "1RB0LD_1RC0LA_1RD1RE_1LE0RD_0LF1LE_1RC1LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_663_20 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD1RG_1LA1LE_1LA0LF_0LD---_0RB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_663_21 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RC_0LE1LB_1LF1LB_0LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_663_22 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_0RF1RA_0LB1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_0LF1LA_0RB1RB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_663_23 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RG1LD_1RA1LA_---0LF_1LB0RF_1RF1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_663_24 : ~halts (TM_from_str "1RB0LE_0LC1RD_---0LD_1LA0RD_0LG1LF_1RG0LB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
