(* BEC7_1190.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1190) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1190_00 : ~halts (TM_from_str "1RB---_0LB1RC_0LD1RA_1RE1RD_1LF0RD_1RB0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_0RD1LA_1LE1LD_1RF0LD_1LB0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_1190_01 : ~halts (TM_from_str "1RB---_0LB1RC_0RD1RA_1LE1RB_0LF0RG_1RF0LE_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_0LD1LA_1RE1LB_0RF0LG_1LF0RE_1RD1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1190_02 : ~halts (TM_from_str "1RB---_0LB1RC_1LD1RA_1RE1RD_1LF0RD_1RB0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1RD1LA_1LE1LD_1RF0LD_1LB0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1190_03 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1LA0LE_1RF0LG_1RB1LF_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1190_04 : ~halts (TM_from_str "1RB---_0LC0RB_1RF1LD_0LE0LE_1LA1RG_1RB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1190_05 : ~halts (TM_from_str "1RB---_0LC0RB_1RF1LD_0LE0LG_1LF0LE_1RB1LE_1LA1RE") c0.
Proof. solve_bec7_vm 1000%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1190_06 : ~halts (TM_from_str "1RB---_0LC0RG_0RA1LD_1LE1LF_0LF1LE_1RA0LE_0LF0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1190_07 : ~halts (TM_from_str "1RB---_0LC1LB_1RE1LD_1LC0LA_0RF0RE_1LG1RF_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1190_08 : ~halts (TM_from_str "1RB---_0LC1LF_0LE1LD_0LC1LA_1RA1LC_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1190_09 : ~halts (TM_from_str "1RB---_0LC1LF_0RC0RD_1LE1LG_0LF1LA_1RD1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1190_10 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_0RD0LE_1RF1LE_0RG0RF_1LB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_1190_11 : ~halts (TM_from_str "1RB---_0LC1RF_0RG0LD_1LE1RD_1LF0LE_0RB0RC_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_0LG0RD_1RE1LD_1RF0RE_0LB0LC_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E F [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1190_12 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RB_1RE0LE_1RF0RA_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LB_1LE0RE_1LF0LA_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1190_13 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LC_0LE0RD_0RC1LF_0LG1LG_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1190_14 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RA_0LE1LD_1RA1LF_0RF0LG_1LD0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D B C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1190_15 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RA_1LE0LD_1RG1RF_1LD1RF_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LA_1RE0RD_1LG1LF_1RD1LF_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1190_16 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RF_1RE0RF_1LF1RD_0LG0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LF_1LE0LF_1RF1LD_0RG0RF_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1190_17 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RC_0LD0LE_1LF1RF_0RG0LE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LC_0RD0RE_1RF1LF_0LG0RE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1190_18 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RB_0LE1LG_1RC0LF_1LE1LF_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1190_19 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RG_0RF0LE_0LA0RA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LG_0LF0RE_0RA0LA_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1190_20 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1LB0LE_0RC1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1RB0RE_0LC1LG_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1190_21 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RA_1LE1RD_0LF0LE_1LG0LD_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LA_1RE1LD_0RF0RE_1RG0RD_0LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1190_22 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RC_0LD1RE_0LF1RG_1RF1LE_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LC_0RD1LE_0RF1LG_1LF1RE_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1190_23 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE0RA_1RA0LF_0LE0LB_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RE0LA_1LA0RF_0RE0RB_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1190_24 : ~halts (TM_from_str "1RB---_1LB1LC_0RD0LC_0LE1RE_1RF1RE_1LB0RG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_0LD0RC_0RE1LE_1LF1LE_1RB0LG_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E C C [1] [0] [1;1] [1;1] 5000%N. Qed.
