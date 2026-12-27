(* BEC7_2111.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2111) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2111_00 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0LE_1LE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0RE_1RE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2111_01 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD0LA_1LE---_0LA0LE_0RG1RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD0RA_1RE---_0RA0RE_0LG1LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2111_02 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC0LA_1RE0RF_1LA---_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC0RA_1LE0LF_1RA---_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2111_03 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC0LA_1RE0RG_1RF---_1LC0RF_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC0RA_1LE0LG_1LF---_1RC0LF_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2111_04 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD---_0RE1RD_1LF1RE_0LA0LF_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD---_0LE1LD_1RF1LE_0RA0RF_1LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2111_05 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0RD_1RE0LA_1LF0RE_0LF0LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD0LD_1LE0RA_1RF0LE_0RF0RD_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2111_06 : ~halts (TM_from_str "1RB1LB_0LC0RA_1LF1LD_1LE---_0LF0LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_2111_07 : ~halts (TM_from_str "1RB1LB_0RC0LC_1LD1LC_1RE0LG_---1RF_0LA0RF_0LE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat C F C [1;0] [0;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2111_08 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RC_0LE1LD_1LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_2111_09 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD---_1RE1RD_1LA0RG_0LB0LB_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD---_1LE1LD_1RA0LG_0RB0RB_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2111_10 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RD0LC_0LA1LE_1RF1LE_0RD0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2111_11 : ~halts (TM_from_str "1RB1LB_1LC0RA_---1LD_1RE0RD_1LF1RD_1LG0LF_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_---1RD_1LE0LD_1RF1LD_1RG0RF_0LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F G [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2111_12 : ~halts (TM_from_str "1RB1LB_1LC1LF_0RA0LD_1RE1LD_0RE0RB_0LG---_1RE0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_2111_13 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE1RF_1RC---_1LG0LF_0RA1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2111_14 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1LE_0LB---_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2111_15 : ~halts (TM_from_str "1RB1LB_1RC1LB_0RD1RF_1LE1RD_0LA0LE_---0RG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RB_0LD1LF_1RE1LD_0RA0RE_---0LG_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2111_16 : ~halts (TM_from_str "1RB1LC_0LC---_1RD1LC_1RA0RE_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1LD1RC_1LA0LE_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2111_17 : ~halts (TM_from_str "1RB1LC_0LC1RD_1LA0LC_1RE0LF_0RB0RG_1LD0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2111_18 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RB_1LE0LF_0LG1RF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2111_19 : ~halts (TM_from_str "1RB1LC_1LA0LC_0LB0RD_1RE1RF_1LC1RG_---1LE_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_0RB0LD_1LE1LF_1RC1LG_---1RE_0LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_2111_20 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LA_1RG0RE_0LA1RF_1RE1RD_1LF---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A F (@nil Sym) (@nil Sym) [1;0;1] [1;0;0] [1;1;1] [1;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2111_21 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD---_1RE1LD_1LD1RB_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2111_22 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD1LG_1RE1LD_0RE1RB_1RE0LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2111_23 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LG_0LE1LD_1RF1LE_0RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2111_24 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0RE_1RB0LG_1RC1RF_---1RC_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0LE_1LB0RG_1LC1LF_---1LC_0RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
