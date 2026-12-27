(* BEC7_1938.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1938) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1938_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1RC_1LA0LE_1LF1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1938_01 : ~halts (TM_from_str "1RB---_0LC0LE_1LF1LD_0RD1LE_0LB0RF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1938_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_1RE0LG_1RB1LF_1LE0LF_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_1938_03 : ~halts (TM_from_str "1RB---_0LC1LD_1RA0LB_1RE0RF_1RG1RC_0LG1RF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1LA0RB_1LE0LF_1LG1LC_0RG1LF_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C B [1] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1938_04 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_1LE1RD_0LF0LE_0RA0LG_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_1RE1LD_0RF0RE_0LA0RG_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1938_05 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0RG_1LE1RD_0LF0LE_0RG0LD_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1LD0LG_1RE1LD_0RF0RE_0LG0RD_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1938_06 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RF_0LE0LC_1LF1LC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1938_07 : ~halts (TM_from_str "1RB---_1LC0LA_1RD0LC_0RD0RE_1LF0LG_1LE1LB_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1938_08 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LC_0RE0RG_1RE0RF_1LB1RF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LD0RC_0LE0LG_1LE0LF_1RB1LF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1938_09 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1LD_1LC0LG_1RD0RF_1RC0RF_0RA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1938_10 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0RD_0RC0LE_1LB1RE_1LE1RG_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LF0LD_0LC0RE_1RB1LE_1RE1LG_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1938_11 : ~halts (TM_from_str "1RB---_1LC0LD_0LF1LD_1RE1LD_0RB0RE_0RG1LF_1LG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1938_12 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_1LE0LD_0RF0LD_0RG1RF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_1RE0RD_0LF0RD_0LG1LF_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1938_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_0RE1LF_1RE1RA_1RG0LG_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_0LE1RF_1LE1LA_1LG0RG_1LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1938_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LE_0LE1RF_1RG0LF_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RE_0RE1LF_1LG0RF_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1938_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0RE1LA_0RG1RF_0RE1LD_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0LE1RA_0LG1LF_0LE1RD_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1938_16 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_0RG0LF_1RF1RA_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_0LG0RF_1LF1LA_1LG0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1938_17 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RE0LF_1RB0LF_1LG0LG_1RE0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1938_18 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LD_1LC1LA_0LF1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1938_19 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LC_1RE1RG_0LB0RF_1LG0RF_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RC_1LE1LG_0RB0LF_1RG0LF_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1938_20 : ~halts (TM_from_str "1RB---_1LC0RD_1RD1RC_1RE0RC_0LE1LF_1RA0LG_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LD1LC_1LE0LC_0RE1RF_1LA0RG_0RF1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1938_21 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_0LE1RG_0LF1RA_0RB0LE_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RF1RD_0RE1LG_0RF1LA_0LB0RE_1LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1938_22 : ~halts (TM_from_str "1RB---_1LC0RF_0LC0LD_1RE1RB_1RD1RG_0RB1RF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RC0RD_1LE1LB_1LD1LG_0LB1LF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1938_23 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0RD_1RC0RD_0RB0LF_0LG1RA_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE0LD_1LC0LD_0LB0RF_0RG1LA_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1938_24 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC0RD_0RB0LF_0LE0LC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC0LD_0LB0RF_0RE0RC_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F E [0] [0] [0;1] [0;1] 5000%N. Qed.
