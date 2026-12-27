(* BEC7_442.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 442) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_442_00 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0LC_0RE1RD_1RF1RG_1LC1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA0RC_0LE1LD_1LF1LG_1RC1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_442_01 : ~halts (TM_from_str "1RB1LA_1RC0RD_0RD0RG_1RE1RD_1LF0RE_0LF0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0LD0LG_1LE1LD_1RF0LE_0RF0RA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_442_02 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LE_1RE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1RE_1LE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_442_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RF_0LA---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LF_0RA---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_442_04 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1RB_0LE0LD_1RE0RB_0RG1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD1LB_0RE0RD_1LE0LB_0LG1LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_442_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_1LF0LG_0RE---_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_442_06 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RD_1LE1RD_---0RF_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD0LD_1RE1LD_---0LF_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_442_07 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA0LC_---0RE_1LE1RF_0RG1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RA0RC_---0LE_1RE1LF_0LG1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_442_08 : ~halts (TM_from_str "1RB1LA_1RC1RG_1LD1RF_1LE0LE_1RF1LD_0LA0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_442_09 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1RC_1LD0RE_1LF1RE_0LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD1LC_1RD0LE_1RF1LE_0RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_442_10 : ~halts (TM_from_str "1RB1LB_0LC1LE_1LA0LD_1LC---_1RF1LE_1RG0RF_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_442_11 : ~halts (TM_from_str "1RB1LB_1LA1RC_1LF0LD_1RE1LD_0RB0RE_---1LG_0LB0LC") c0.
Proof. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_442_12 : ~halts (TM_from_str "1RB1LB_1LC0LA_1LE0LD_1RE1LG_1RF1LE_0LD0RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_442_13 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RD1LB_1LB0RE_1RD0RE_0LA0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_442_14 : ~halts (TM_from_str "1RB1LB_1RC---_1LD1RD_0RG0RE_1LF0RE_0LF1LC_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_1RD1LD_0LG0LE_1RF0LE_0RF1RC_0LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_442_15 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_0LE1RF_0RB---_1LG0LF_0RA1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_442_16 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1RE_0LB1LF_---1RB_1LB0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RA1LE_0RB1RF_---1LB_1RB0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_442_17 : ~halts (TM_from_str "1RB1LC_0LA1RB_1LA0RD_1RE1RC_1LF---_1LG0RF_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LB_1RA0LD_1LE1LC_1RF---_1RG0LF_0RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_442_18 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RG_0LE1LA_1RC1LF_0LB---_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_442_19 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_1LF1RD_0LG0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_442_20 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LC_0LF1RE_1RD0RE_1LG1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_442_21 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0RA_1LE0RD_0LE0LF_1RF0RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_1LD0LA_1RE0LD_0RE0RF_1LF0LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_442_22 : ~halts (TM_from_str "1RB1LC_1LA0LC_0LB0RD_1RE1RF_1LC1RG_---0RG_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_0RB0LD_1LE1LF_1RC1LG_---0LG_0LE1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_442_23 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LA_0RF1RE_---0RB_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RA_0LF1LE_---0LB_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_442_24 : ~halts (TM_from_str "1RB1LC_1LA1LG_0LD0RC_1RE1LF_1RC1LE_---0LG_1RE0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
