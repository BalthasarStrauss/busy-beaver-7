(* BEC7_180.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 180) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_180_00 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RA0LD_1LB0LC_1RF0RF_---0RG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LA0RD_1RB0RC_1LF0LF_---0LG_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_180_01 : ~halts (TM_from_str "1RB1LE_1LC1RA_1LD0LC_1LA1LD_1RG1RF_0RC0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1RD0RC_1RA1RD_1LG1LF_0LC0LE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_180_02 : ~halts (TM_from_str "1RB1LE_1LC1RA_1LD0LC_1LA1LD_1RG1RF_1LD0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1RD0RC_1RA1RD_1LG1LF_1RD0LE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_180_03 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RF_0LE1LE_1RF1LD_0RG0LA_1RA0RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_180_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RE_0LA1LB_1RC0LE_0RG0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LE_0RA1RB_1LC0RE_0LG0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_180_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RC_1LE1RC_0LF---_1LA1LG_0LE0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_180_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RC_1LE1RC_0LF---_1LA1LG_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_180_07 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0LC_0LF1RF_1RB0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_180_08 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD0RE_0LG0RB_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_180_09 : ~halts (TM_from_str "1RB1LE_1RC1LF_0LC0RD_1RE1RA_1LB1RG_0LB---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0RC0LD_1LE1LA_1RB1LG_0RB---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_180_10 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LB0RD_0RE---_1RF0LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_0RB0LD_0LE---_1LF0RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_180_11 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD---_1LA0RE_1LA1RF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD---_1RA0LE_1RA1LF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_180_12 : ~halts (TM_from_str "1RB1LF_0LB0LC_1RD1LC_1RE0RF_1LA---_1RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB0RC_1LD1RC_1LE0LF_1RA---_1LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_180_13 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE0LF_0RF---_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_180_14 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LE1LD_1LB1LA_0RF1LD_1LA---_1RC0RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_180_15 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LC0RE_1RD0RD_1LE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_180_16 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RG_1LE1RB_1LF1RE_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1LD1LG_1RE1LB_1RF1LE_0RA0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_180_17 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_0LE1LG_1RC1LE_1LA---_1RG1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_180_18 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD1RE_1RE---_0LA0RE_1LA1LG_0LC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E C [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_180_19 : ~halts (TM_from_str "1RB1LF_0RC1RB_0LD0LC_0LE---_0RG1RF_1LA0RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_0RD0RC_0RE---_0LG1LF_1RA0LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_180_20 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD1LC_1RB0LF_0LA0RE_0LB0LG_---1LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat C E C [1;0] [0;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_180_21 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD0RB_0LB1RC_1LF---_1LG0LF_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1LD0LB_0RB1LC_1RF---_1RG0RF_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_180_22 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RG_1LE---_1RA0LF_0RG1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_180_23 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE---_0RF1LC_1RC1LF_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_180_24 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_0LE0LF_1RE1LC_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
