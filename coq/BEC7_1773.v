(* BEC7_1773.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1773) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1773_00 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RE_0LE1LD_1RA0RF_1LG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1RD0LE_0RE1RD_1LA0LF_1RG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1773_01 : ~halts (TM_from_str "1RB---_0LC0LG_1LA1LD_1RE1LC_0RE1RF_1LF1LB_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1773_02 : ~halts (TM_from_str "1RB---_0LC0RB_0RE0LD_0LE1LD_1RA1LF_1LG1RF_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_1773_03 : ~halts (TM_from_str "1RB---_0LC0RE_0LD1LB_1RE0LG_1LF0LB_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1773_04 : ~halts (TM_from_str "1RB---_0LC1LB_1LG0LD_0RE0RD_1LF1RE_1LA0LB_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1773_05 : ~halts (TM_from_str "1RB---_0LC1LF_0RD0RC_1LE0LG_0LF1LA_1RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1773_06 : ~halts (TM_from_str "1RB---_0LC1RF_1RF1LD_1LE1LG_0LC0LE_1RG0RA_0RG1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1773_07 : ~halts (TM_from_str "1RB---_0RC0LF_0LD0RC_0RE1LF_1RC1LE_0LG1LG_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1773_08 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RA_1RE1RD_1LF0RF_1RB1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LA_1LE1LD_1RF0LF_1LB1RB_0RB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1773_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RC_0LE0LD_1RF0LF_1LE0RG_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LC_0RE0RD_1LF0RF_1RE0LG_1LG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1773_10 : ~halts (TM_from_str "1RB---_0RC0RB_1LC1RD_0RA1RE_0LF0LD_0LD1LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1773_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE0LD_1RA0RF_1LD1RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LF_0RE0RD_1LA0LF_1RD1LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1773_12 : ~halts (TM_from_str "1RB---_0RC1RB_0RD0RA_1LE0RD_0LE0LF_1RF1RG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_0LD0LA_1RE0LD_0RE0RF_1LF1LG_1RE0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1773_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LC_0LE0RC_1RF0LD_0RF0RG_1LG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1773_14 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1RB0LE_0LG1RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1LB0RE_0RG1LG_0RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1773_15 : ~halts (TM_from_str "1RB---_1LC---_1LE0LD_1LC0LB_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1773_16 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1LB_0RE0RF_0RA1RF_1RG1RD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1RD1RB_0LE0LF_0LA1LF_1LG1LD_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1773_17 : ~halts (TM_from_str "1RB---_1LC0RA_0LE1RD_0RG1RE_1LF1RE_0RC0LF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RE1LD_0LG1LE_1RF1LE_0LC0RF_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1773_18 : ~halts (TM_from_str "1RB---_1LC0RA_0RD0LC_1RE0LF_0RB1LF_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LD0RC_1LE0RF_0LB1RF_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1773_19 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_0RB1RE_1LF1RE_1LG0LF_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_0LB1LE_1RF1LE_1RG0RF_0LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1773_20 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_1LE0LD_0RE1RF_0RG0LC_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_1RE0RD_0LE1LF_0LG0RC_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1773_21 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1LE1LG_0RF1RF_1RF1RA_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1RE1RG_0LF1LF_1LF1LA_1LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1773_22 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_0RE1RG_1LC1RE_0RA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RB_0LE1LG_1RC1LE_0LA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1773_23 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0LE0LD_1RE0RF_1LD1RB_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0RE0RD_1LE0LF_1RD1LB_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1773_24 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LD_0RE0RF_1LA0LE_1LE1RG_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_1LD0RD_0LE0LF_1RA0RE_1RE1LG_1LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
