(* BEC7_1369.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1369) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1369_00 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LG1LD_0LE0LC_1RA0LA_0RB0RF_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1369_01 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LG0LF_---1LD_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_1369_02 : ~halts (TM_from_str "1RB1RD_1RC1RA_0RD1RE_1LE0LE_1RF0LD_1LB0RG_0RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1369_03 : ~halts (TM_from_str "1RB1RD_1RC1RF_0RD---_1LE0RD_0LE1LA_0RG0LA_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0LD---_1RE0LD_0RE1RA_0LG0RA_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=100 *)
Lemma bec7_1369_04 : ~halts (TM_from_str "1RB1RE_0RC---_0LC1LD_1LE0LD_1RF1LG_1RA0RF_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_0RC1RD_1RE0RD_1LF1RG_1LA0LF_0LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1369_05 : ~halts (TM_from_str "1RB1RE_0RC0RB_1RD1RB_1LA---_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_1LD1LB_1RA---_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1369_06 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0LC1RG_1LF0RE_0LF0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0RC1LG_1RF0LE_0RF0RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1369_07 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_1LA0RG_1LF0RE_0LF0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_1RA0LG_1RF0LE_0RF0RA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1369_08 : ~halts (TM_from_str "1RB1RE_1LB1RC_0RG1RD_0RE---_1LF0RE_0LF1LA_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1LC_0LG1LD_0LE---_1RF0LE_0RF1RA_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1369_09 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RC_0LE0LD_1RF1LF_0RA0RG_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD1LC_0RE0RD_1LF1RF_0LA0LG_0LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1369_10 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RE1LD_0RA0LB_1RF1LE_0LC0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1369_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RE0LD_0LC1LB_0LF1RF_1RG1RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LE0RD_0RC1RB_0RF1LF_1LG1LA_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1369_12 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE0LD_0LC1LB_1RF0RG_1RB1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RE0RD_0RC1RB_1LF0LG_1LB1LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1369_13 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RE0LD_0LC1LB_0RB1RA_1RB1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LE0RD_0RC1RB_0LB1LA_1LB1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1369_14 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0LG_0RF---_1RD1RE_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0RG_0LF---_1LD1LE_0RA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1369_15 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RC_0LA1LD_0LF---_0LG1LG_1LE1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1369_16 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RD_1LA1RD_1LF0RE_0LF0LG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LD_1RA1LD_1RF0LE_0RF0RG_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1369_17 : ~halts (TM_from_str "1RB1RE_1RC---_1RD1RE_0LC1RA_1LF0RG_0LF0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD1LE_0RC1LA_1RF0LG_0RF0RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_1369_18 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RB_1LE1LD_1RF0LD_1RG0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0LB_1RE1RD_1LF0RD_1LG0LA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1369_19 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD0RG_0LE---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RB_1LD0LG_0RE---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1369_20 : ~halts (TM_from_str "1RB1RE_1RC1RF_0RD---_0LD1LA_1LD0RE_0RG1LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_0LD---_0RD1RA_1RD0LE_0LG1RG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1369_21 : ~halts (TM_from_str "1RB1RF_0LB1LC_1RD1RG_1LA1RE_0RF---_0LC1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB1RC_1LD1LG_1RA1LE_0LF---_0RC1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1369_22 : ~halts (TM_from_str "1RB1RF_0LC---_1LF0LD_1LE0RA_0LC0LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1369_23 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG1LD_0LE0LD_0RF0LE_1RA1RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_0LG1RD_0RE0RD_0LF0RE_1LA1LC_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1369_24 : ~halts (TM_from_str "1RB1RF_0LC1RD_0LC1LA_0RE0RG_0LA1RE_1LC0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LD_0RC1RA_0LE0LG_0RA1LE_1RC0LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
