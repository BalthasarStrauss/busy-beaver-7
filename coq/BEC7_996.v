(* BEC7_996.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 996) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_996_00 : ~halts (TM_from_str "1RB---_0LC0LE_1LD1LB_1LA0LB_1RF1LE_1RG0RF_0LG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_996_01 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RA_0LE1LD_1RA1LF_1RG0LG_1RC0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D B C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_996_02 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1LE0LE_0LG1LF_0LA1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_996_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1LE0LF_0LA1LF_0LG1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_996_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LC_1LE1RF_1RB0LE_1RB0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0RC_1RE1LF_1LB0RE_1LB0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_996_05 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RG_1RF0LE_0LG0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LG_1LF0RE_0RG0LA_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_996_06 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0RA_1LE1LB_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1LD0LA_1RE1RB_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_996_07 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LC_1RE0RD_1LF0RE_1LG0LA_0LB1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_996_08 : ~halts (TM_from_str "1RB---_1LC0LA_0RD0RC_1LE0LG_0LF0LB_1RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_996_09 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1RD_1LB1RD_0RF1RC_0LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LE1LD_1RB1LD_0LF1LC_0RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_996_10 : ~halts (TM_from_str "1RB---_1LC0LE_0LD0LC_0RE1LE_1RF1RG_0RE0RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0RD0RC_0LE1RE_1LF1LG_0LE0LG_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_996_11 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_0RD1LA_1LE1RF_1LC1LG_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_996_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_0LC1LE_0RG0RF_1RA0LF_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LC0RD_0RC1RE_0LG0LF_1LA0RF_1RD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_996_13 : ~halts (TM_from_str "1RB---_1LC0RG_0RD1RC_1LE1RD_0LF0LE_0LC1LG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LD1LC_1RE1LD_0RF0RE_0RC1RG_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_996_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1RC0RE_1RC---_0RB0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_1LC0LE_1LC---_0LB0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_996_15 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1RC1LE_0RC---_0RB0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_1LC1RE_0LC---_0LB0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_996_16 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1RG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_996_17 : ~halts (TM_from_str "1RB---_1LC1LC_1LF0LD_1RE1LD_0RC0RE_0LG1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_996_18 : ~halts (TM_from_str "1RB---_1LC1LE_0RD1LD_1LA0LG_1RF0LE_0RF0RB_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_996_19 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_0RE0LD_0LC1RF_0RG0RA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_0LE0RD_0RC1LF_0LG0LA_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_996_20 : ~halts (TM_from_str "1RB---_1LC1LF_0RF1LD_0LE1LA_0RB1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_996_21 : ~halts (TM_from_str "1RB---_1LC1LG_0LE1LD_1LB1LA_1RF1LE_0RF0RD_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_996_22 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1LE0RG_1RF1LD_1RD1RF_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1RE0LG_1LF1RD_1LD1LF_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_996_23 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_1RB0RB_0RF1LE_1RG0LC_1RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RE0LD_1LB0LB_0LF1RE_1LG0RC_1LC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_996_24 : ~halts (TM_from_str "1RB---_1LC1RA_1RG0RD_1LE1RD_0LF0LE_1RC0LC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LG0LD_1RE1LD_0RF0RE_1LC0RC_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
