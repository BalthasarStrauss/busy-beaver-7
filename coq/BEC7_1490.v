(* BEC7_1490.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1490) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1490_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB1RG_1RF1LE_0RA0RF_0LG0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1490_01 : ~halts (TM_from_str "1RB---_0LC0RB_0RA1LD_1LE0LF_1RC0LA_1LG0LG_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1490_02 : ~halts (TM_from_str "1RB---_0LC0RB_0RE1LD_1LE0LG_1RF0LG_1RB1LF_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1490_03 : ~halts (TM_from_str "1RB---_0LC0RB_0RG1LD_1LE0LF_1RC0LA_1LG0LA_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1490_04 : ~halts (TM_from_str "1RB---_0LC1LB_1RE1LD_1LC0LA_0RF0RE_1LG1RF_1RF0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1490_05 : ~halts (TM_from_str "1RB---_0LC1RD_0RD0RC_1LE0LG_0LF1RE_1LA1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1490_06 : ~halts (TM_from_str "1RB---_0LC1RG_1RD0RC_1LE0LF_1LA1LF_0LD0RG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1490_07 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1LF_1LB0LA_1RC1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1490_08 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LG_1RE1RG_1LF1RE_1LB0LF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RG_1LE1LG_1RF1LE_1RB0RF_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1490_09 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RG_1LE0RC_0LG0LF_0LE1LD_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LG_1RE0LC_0RG0RF_0RE1RD_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1490_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1LB0LE_0RC1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1RB0RE_0LC1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1490_11 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RF_0LB1RC_1LF0LE_0RG0LE_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LF_0RB1LC_1RF0RE_0LG0RE_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1490_12 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LC_1RE1LC_1RF0RE_1LG1RB_0LE0LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1490_13 : ~halts (TM_from_str "1RB---_1LB0LC_0RD1LC_1LE0LF_1RD0LA_1RG1LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1490_14 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB0RE_1RG1LF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1490_15 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_1LE0LD_0RE1RF_0RG1LD_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_1RE0RD_0LE1LF_0LG1RD_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1490_16 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1RB_0RF1RG_1LD1RF_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1LB_0LF1LG_1RD1LF_1LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1490_17 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_0RG1RF_0LF1RA_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_0LG1LF_0RF1LA_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1490_18 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_0RG1RF_1RA0LE_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_0LG1LF_1LA0RE_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1490_19 : ~halts (TM_from_str "1RB---_1LC0RB_0LG1LD_1RE0LD_0RE0RF_1LF1LA_1LG1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1490_20 : ~halts (TM_from_str "1RB---_1LC0RF_1RF1LD_1LE1LG_0RE0LC_0LB1RA_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1490_21 : ~halts (TM_from_str "1RB---_1LC0RG_0LC0LD_1RE1RB_1LE1RF_0RA1RD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC0RD_1LE1LB_1RE1LF_0LA1LD_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1490_22 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LB_0RB1RF_0LG1RE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RB_0LB1LF_0RG1LE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1490_23 : ~halts (TM_from_str "1RB---_1LC1LB_0RD1RC_1LE0RC_0LF1LA_1RD0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1490_24 : ~halts (TM_from_str "1RB---_1LC1LC_1LF1LD_1RE0LD_0RE0RC_0LG1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.
