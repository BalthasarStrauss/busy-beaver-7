(* BEC7_1825.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1825) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1825_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LA1LA_0RF1RE_1LF0RG_0RC1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0RA1RA_0LF1LE_1RF0LG_0LC1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1825_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LD1LB_1RB1LD_---0RF_1LA1RG_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RD1RB_1LB1RD_---0LF_1RA1LG_1LF1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1825_02 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RG0RD_0RC0LE_1LA1RE_1RC---_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LG0LD_0LC0RE_1RA1LE_1LC---_1LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1825_03 : ~halts (TM_from_str "1RB0LA_1LC1RF_---1LD_1RE1LG_1RG0RF_0RD1RE_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LF_---1RD_1LE1RG_1LG0LF_0LD1LE_1RA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1825_04 : ~halts (TM_from_str "1RB0LA_1RC0LE_1LD1LF_1RA1LB_0LB---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1825_05 : ~halts (TM_from_str "1RB0LA_1RC0RC_1LD0RG_0RF1LE_0RC0LD_1LB---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LC_1RD0LG_0LF1RE_0LC0RD_1RB---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1825_06 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD0LC_1RE---_1LA1LE_1LC1RG_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD0RC_1LE---_1RA1RE_1RC1LG_1LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1825_07 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RD_1LE1RA_1RB0LE_0RG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LF_1RD1LD_1RE1LA_1LB0RE_0LG0RD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1825_08 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RD_1LE1RA_1RB0LE_0RG1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LF_1RD1LD_1RE1LA_1LB0RE_0LG1LB_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1825_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_0LC0LG_1RA---_1RB0RC_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LE0RD_0RC0RG_1LA---_1LB0LC_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1825_10 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LF0RD_1LE1RD_---1LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1825_11 : ~halts (TM_from_str "1RB0LB_1LC1RB_1LD0LC_0RE0LF_1RG1RF_0RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LB_1RD0RC_0LE0RF_1LG1LF_0LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1825_12 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD---_1LB0RE_0RF1RF_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD---_1RB0LE_0LF1LF_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1825_13 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RC_0LD1LE_0LF0LA_1RB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1825_14 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD0RC_0LE0RD_1LA1LF_0LA0LG_---0RE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1825_15 : ~halts (TM_from_str "1RB0LB_1RC1LG_1LD1RC_0RE0LD_1RF1RA_0LA0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RG_1RD1LC_0LE0RD_1LF1LA_0RA0LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1825_16 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1RF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1825_17 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LC_1RE1LC_1RF0RB_1RA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RC_1LE1RC_1LF0LB_1LA1LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [0;1;1;1] [0;0;0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1825_18 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LB1LA_1RF0RE_1LG0RD_---0LA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C E (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [0;1;1;1] [0;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1825_19 : ~halts (TM_from_str "1RB0LC_1LC1LE_1RD0LD_1LE0RD_0LF1LE_1RC1LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1825_20 : ~halts (TM_from_str "1RB0LD_0LC0LF_0LD1LB_0LE1RB_1RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1825_21 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1RG0LE_0LF1LD_0RC---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1825_22 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LF0RD_1LA0RD_0RB0LD_1LG---_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1825_23 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD1LG_0LE0RD_0RC1LF_1RC---_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1825_24 : ~halts (TM_from_str "1RB0LD_0RC0RB_1RD---_0LE1LG_1RA0LF_1LG0LA_0RF1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
