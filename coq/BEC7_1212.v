(* BEC7_1212.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1212) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1212_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LG_1RE1RG_1RF0RA_1LB0RF_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0RG_1LE1LG_1LF0LA_1RB0LF_0LE1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1212_01 : ~halts (TM_from_str "1RB---_0LB1LC_1LD0RE_1LA1LB_0RC1RF_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1212_02 : ~halts (TM_from_str "1RB---_0LC0LD_0LE1LA_1RE1LD_1RF0RE_1LG0RF_1LB1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1212_03 : ~halts (TM_from_str "1RB---_0LC0LF_0LE1LD_0LC0RE_1RA1LC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1212_04 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_1LE1RD_1RF0LE_0LB1RB_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_1RE1LD_1LF0RE_0RB1LB_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1212_05 : ~halts (TM_from_str "1RB---_0LC1RG_0LF1RD_0RE1RC_1LF0RD_0LF0LG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_0RF1LD_0LE1LC_1RF0LD_0RF0RG_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1212_06 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RA_1LE0RB_1LF1RE_0LG0LF_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LA_1RE0LB_1RF1LE_0RG0RF_1RB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1212_07 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RB_0LB0LE_1LF1LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1212_08 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RC_0LE0LD_1RF0RC_0RG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LC_0RE0RD_1LF0LC_0LG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1212_09 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0LG_1RE1LC_1RF1LE_0LD0RF_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_1212_10 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0LD_0RA0LC_1RG0RD_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LE_0RE0RD_0LA0RC_1LG0LD_1RG0LF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat A C (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1212_11 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE0LB_1RA0LF_0LE0LB_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RE0RB_1LA0RF_0RE0RB_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1212_12 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE0RA_1RA0LF_0LE0LB_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RE0LA_1LA0RF_0RE0RB_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1212_13 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LC_1RE0RD_1LF0RE_0LB0LG_1RB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1212_14 : ~halts (TM_from_str "1RB---_1LC0RA_0LE1RD_0RG1LE_1LF1RE_0RC0LF_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RE1LD_0LG1RE_1RF1LE_0LC0RF_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1212_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_0RE0LG_0LF---_1RA0RA_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1212_16 : ~halts (TM_from_str "1RB---_1LC0RB_0RD1LA_1RG0LE_1LF0LB_0LC1LE_1LF0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1212_17 : ~halts (TM_from_str "1RB---_1LC0RD_0RD1RC_1LE0RG_1LF1LA_0RE0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LD1LC_1RE0LG_1RF1RA_0LE0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1212_18 : ~halts (TM_from_str "1RB---_1LC0RD_1RD1RC_1LE0RG_0LD1LF_1RC0LF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LD1LC_1RE0LG_0RD1RF_1LC0RF_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1212_19 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_1LE1RG_1LF1RA_0RD0LF_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RF1RD_1RE1LG_1RF1LA_0LD0RF_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1212_20 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC1RD_0RB0LF_0LE0LE_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC1LD_0LB0RF_0RE0RE_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1212_21 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF0RG_1LD0RG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF0LG_1RD0LG_1LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1212_22 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0RE1LC_0RA1RF_1RD0RG_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0LE1RC_0LA1LF_1LD0LG_1LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1212_23 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_1LE1RD_1RF0LE_0LG1LB_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_1RE1LD_1LF0RE_0RG1RB_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1212_24 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_0RF0LE_0LD1RG_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_0LF0RE_0RD1LG_0LB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
