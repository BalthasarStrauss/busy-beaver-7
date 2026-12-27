(* BEC7_1894.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1894) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1894_00 : ~halts (TM_from_str "1RB---_0LB0LC_1LD1LB_1RE0RF_0RG1RF_0RD1LA_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1RD1RB_1LE0LF_0LG1LF_0LD1RA_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1894_01 : ~halts (TM_from_str "1RB---_0LB1RC_0RD0RA_1LE1RG_0LF0LE_1RA1LD_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_0LD0LA_1RE1LG_0RF0RE_1LA1RD_1LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1894_02 : ~halts (TM_from_str "1RB---_0LC0LD_1LD1LA_1RE1LC_0RF0RE_1LF0LG_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1894_03 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RG_1RF1LG_0RA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_1894_04 : ~halts (TM_from_str "1RB---_0LC0RE_0LF1LD_0LE1LB_1RF1LG_0RG0RF_0LA0RE") c0.
Proof. solve_becpos7_vm 1000%N 4%nat D G (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1894_05 : ~halts (TM_from_str "1RB---_0LC1LB_1LE1LD_1LA0LB_1RF1LE_0RG0RF_1LD1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1894_06 : ~halts (TM_from_str "1RB---_0LC1RA_1RC0RD_1LE1RD_1LF0LE_1RG0LF_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1LC0LD_1RE1LD_1RF0RE_1LG0RF_0LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1894_07 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0LG_1RE1LC_1RF0RE_1LB0RF_1LD1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=11 *)
Lemma bec7_1894_08 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RA_0LE1LD_1RA1LF_1RG0LG_1LD0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1894_09 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LG_1LE1RA_1RC0LF_1RC1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1894_10 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0RG_1LE1RD_0LF0LE_0RA1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1LD0LG_1RE1LD_0RF0RE_0LA1RD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1894_11 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RC_0LD1LE_1RF0LE_0RG1RA_1RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LC_0RD1RE_1LF0RE_0LG1LA_1LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1894_12 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LA_1LE1LG_0LF1LD_0RA0LE_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat E B G [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1894_13 : ~halts (TM_from_str "1RB---_0RC1LF_0LC1LD_1RE0LD_0RF1RA_1RF1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RC1RD_1LE0RD_0LF1LA_1LF1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1894_14 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RC_0LE0LD_0RG0LF_1RG1LE_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD1LC_0RE0RD_0LG0RF_1LG1RE_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_1894_15 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RB_1LE1RE_0LG1LF_0LE0LG_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat G B C [0] [0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1894_16 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RC_0LD1LE_0LF1RG_1RF1LE_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LC_0RD1RE_0RF1LG_1LF1RE_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1894_17 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RB_0LE1LD_0LA1LF_1LG1LF_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1894_18 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0LD_1RE1LD_0LA0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1894_19 : ~halts (TM_from_str "1RB---_1LB1RC_0RA0RD_0LE0RC_0RF1LE_1RG0LD_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LA0LD_0RE0LC_0LF1RE_1LG0RD_1LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=1 *)
Lemma bec7_1894_20 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB0LE_0RE0LF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1894_21 : ~halts (TM_from_str "1RB---_1LC0LG_0LE1LD_0LB1RG_1LF1LA_1RG1LE_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G D [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1894_22 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1LC0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1894_23 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_1LC1RF_0RD0LE_0RB1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_1RC1LF_0LD0RE_0LB1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1894_24 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1LD_0RE1RE_1RC0RE_0RB0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF1RD_0LE1LE_1LC0LE_0LB0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
