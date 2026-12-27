(* BEC7_2018.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2018) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_2018_00 : ~halts (TM_from_str "1RB0LA_1LC0RB_1RD1LA_0LF0LE_---0RC_1RA1LG_1LD1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2018_01 : ~halts (TM_from_str "1RB0LA_1LC1RC_0RG0LD_0RE0LC_1RF---_0RE0RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LC_0LG0RD_0LE0RC_1LF---_0LE0LB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2018_02 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD---_1LA1RF_0LC0LB_1RD1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RE_0LD---_1RA1LF_0RC0RB_1LD1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2018_03 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LG1LD_0RE0RD_1LF1RE_---1LA_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2018_04 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD0RG_1LB0RE_1LF1RE_0RC0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD0LG_1RB0LE_1RF1LE_0LC0RF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2018_05 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LG0LD_1LE---_0RE0RF_1LA1RF_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2018_06 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LG1LD_0RD0RE_1LF1RE_---1LA_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2018_07 : ~halts (TM_from_str "1RB0LB_1RC1RF_0RD---_1RE0RC_1LF1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LF_0LD---_1LE0LC_1RF1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2018_08 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LA0RD_0LE---_1LF1LG_1LA1LD_0RB1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2018_09 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1RA_1LE0RG_0RC0LF_0LE0RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD1LA_1RE0LG_0LC0RF_0RE0LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2018_10 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_0LE1LG_1RF0LE_0RF0RB_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_2018_11 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD0LF_1RE---_1LF1LC_0RB1LE_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_0RD0RF_1LE---_1RF1RC_0LB1RE_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;1;0] [0;1;0] [1;1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2018_12 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RE0LD_1LB1RF_1LG0RD_1RE---_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LE0RD_1RB1LF_1RG0LD_1LE---_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2018_13 : ~halts (TM_from_str "1RB0LC_1RC0LF_1RD1RA_1RE0LG_1LB0RD_0LB1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RF_1LD1LA_1LE0RG_1RB0LD_0RB1RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2018_14 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1RD_1LA1LD_0RB1RE_0RC1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2018_15 : ~halts (TM_from_str "1RB0LD_1LC1LD_1LA1RC_1LE1LD_0LF---_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2018_16 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_1LE1LA_0LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2018_17 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD0LC_0RD0RE_0LF1RG_1LF1LB_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D E [1] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2018_18 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RE_0LA1LD_0LD0RF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LE_0RA1RD_0RD0LF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2018_19 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LG1LC_0LA0LF_1RF0RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RG1RC_0RA0RF_1LF0LE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_2018_20 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RG_0RE1LD_1RF0LC_1RA0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1LG_0LE1RD_1LF0RC_1LA0LD_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B D (@nil Sym) (@nil Sym) [1;1;1;1] [0;1;0;0] [1;1;1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2018_21 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RC_0LE1LB_1LF1LB_0LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2018_22 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_0LF1RA_1RB0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_0RF1LA_1LB0LE_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2018_23 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_1LE1RF_1RB1RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_1RE1LF_1LB1LC_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=11 *)
Lemma bec7_2018_24 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1LC_1LG0LC_1RF0RG_1RG---_0LD0RE") c0.
Proof. solve_bec7_vm 1000%N 0%nat C E F [0] [1] [1;1] [1;1] 5000%N. Qed.
