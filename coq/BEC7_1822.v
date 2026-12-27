(* BEC7_1822.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1822) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1822_00 : ~halts (TM_from_str "1RB---_0LC0LA_1RD1LC_0RE0RD_1LE0LF_0RB1LG_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1822_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1LB0LE_1RF0LG_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1822_02 : ~halts (TM_from_str "1RB---_0LC0RF_0LD1LC_1RE1LG_1RF1LG_0RA0RB_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_1822_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0LD_0RB0RD_0LF1LG_1RD1LB_0LA0LD") c0.
Proof. solve_becpos7_vm 1000%N 4%nat C F (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1822_04 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LD_1RE1LG_0LF0RE_0RB1LB_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1822_05 : ~halts (TM_from_str "1RB---_0LC1RC_0RA1RD_0RE1LD_1RF0LG_1RG0RE_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_0LA1LD_0LE1RD_1LF0RG_1LG0LE_0RD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1822_06 : ~halts (TM_from_str "1RB---_0LC1RD_0RD0RC_1LE0LG_0LF1RF_1LA1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1822_07 : ~halts (TM_from_str "1RB---_0LC1RG_1RD1LC_1LF1LE_0LD0LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1822_08 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1RE0LE_0LG1LF_0LA1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1822_09 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LE_1LE0RF_0RD0LC_1RG0LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RE_1RE0LF_0LD0RC_1LG0RG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1822_10 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RA_1RE1RB_1LF0RD_1LB0LG_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LA_1LE1LB_1RF0LD_1RB0RG_0RF1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1822_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_1LE1RD_1RB0LE_1LA0RF_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LF_1RE1LD_1LB0RE_1RA0LF_1RC1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1822_12 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RA_1LE1RD_0LF0LE_1LB0LG_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1LD0LA_1RE1LD_0RF0RE_1RB0RG_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1822_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RF_1RB0LE_1LB0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LF_1LB0RE_1RB0LG_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1822_14 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RG_1LE1RD_0LF0LE_0RA0LF_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LG_1RE1LD_0RF0RE_0LA0RF_0LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1822_15 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RF_1LE1RC_0RF0LE_0LG1RA_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LF_1RE1LC_0LF0RE_0RG1LA_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1822_16 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LC_1RE0RD_1LF0RE_0LB1LG_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1822_17 : ~halts (TM_from_str "1RB---_1LC0LA_1RD1LC_0RE0RD_1LE0LF_1RG1LF_0RE0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1822_18 : ~halts (TM_from_str "1RB---_1LC0LB_0RF1RD_---1LE_1LB1RE_0RG1RC_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LF1LD_---1RE_1RB1LE_0LG1LC_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=11 *)
Lemma bec7_1822_19 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0LD_1LA1LG_1LB1RF_0RF1RE_0RG0LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat B F F [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1822_20 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_0LE0RD_1RC1LF_1RG1RF_0LB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1822_21 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB1RC_0LF0RF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1822_22 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_0LB0RG_1RF1LE_0LG0RF_1RF0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1822_23 : ~halts (TM_from_str "1RB---_1LC0LG_0LD1LB_1RE0LD_0RE0RF_0LA1LD_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1822_24 : ~halts (TM_from_str "1RB---_1LC0LG_1LF0RD_0LB0RE_0RD1RF_1RD0LC_0LA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
