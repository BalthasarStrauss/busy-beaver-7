(* BEC7_1346.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1346) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1346_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_1RA1LE_0LG0LF_0RE1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1346_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD0RA_0LE---_0LF1LE_1LG0LF_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1346_02 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LC1RD_0LA1LE_0RF---_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RC1LD_0RA1RE_0LF---_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1346_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD---_0RE1LD_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD---_0LE1RD_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1346_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LE_0LA---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1RE_0RA---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1346_05 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RG_0LD0LA_1RF1RE_1LD0RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LG_0RD0RA_1LF1LE_1RD0LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1346_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_0LF0LF_1RD1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1346_07 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RG_1RE---_1LF0RE_0LF0LA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LG_1LE---_1RF0LE_0RF0RA_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1346_08 : ~halts (TM_from_str "1RB1LB_0RC0RD_1LD0LE_0LC1LF_1LA---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1346_09 : ~halts (TM_from_str "1RB1LB_1LA0RC_0LD0RB_1LE0LF_0RA1RF_---1LG_1LD1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_1346_10 : ~halts (TM_from_str "1RB1LB_1LC1RF_---0LD_1LE0LA_1RF1LG_1RB0RF_1LE0RD") c0.
Proof. solve_bec7_vm 1000%N 0%nat G F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1346_11 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RG_0RE1RC_1LF1RE_0LB0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LG_0LE1LC_1RF1LE_0RB0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1346_12 : ~halts (TM_from_str "1RB1LB_1RC0RE_0RD1RG_1LA1RD_1LF1RE_1LB0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LE_0LD1LG_1RA1LD_1RF1LE_1RB0RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1346_13 : ~halts (TM_from_str "1RB1LB_1RC1RE_0RD1RC_1LA1RG_1LF0RE_0LF1LB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LE_0LD1LC_1RA1LG_1RF0LE_0RF1RB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1346_14 : ~halts (TM_from_str "1RB1LC_0LA0RC_1LD0LG_0LE---_1RF0RE_1RB1RE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LC_1RD0RG_0RE---_1LF0LE_1LB1LE_1RA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C A [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1346_15 : ~halts (TM_from_str "1RB1LC_0LA1LF_1LD0LC_1LE---_1RF0LD_1RG0LF_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_1346_16 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD---_0LE0LD_1LF1LE_1RB1LD_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1346_17 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1LG_1LE---_1RA0LF_0RG1LD_0LE1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1346_18 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1LG_1LE---_1RA0LF_0RG1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1346_19 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RB_1LE0LF_1LG1RA_---1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1346_20 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_1LE0RF_---1LG_0LG1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1346_21 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD1RE_1RA0RF_---1RC_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD1LE_1LA0LF_---1LC_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1346_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB0LG_1RE0LD_0RE0RF_1RB1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1346_23 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LD_1LE1LD_1RF0LE_0RF0RG_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_1346_24 : ~halts (TM_from_str "1RB1LC_1LC0LD_0LE1LD_0LB0LF_1RF---_1RG0LF_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [0] [0] [1] [0] 5000%N. Qed.
