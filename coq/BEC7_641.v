(* BEC7_641.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 641) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_641_00 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0RB_1RC0LG_1RC1LF_---0LC_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_641_01 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD0RC_0LA0RB_1LG1RF_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_641_02 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LD0RF_0RG0RD_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_641_03 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA1RC_1LF0LF_---0LG_1LB0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_641_04 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD---_1LA0RE_0LC0RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD---_1RA0LE_0RC0LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_641_05 : ~halts (TM_from_str "1RB1LF_0RC1LC_1RD0RA_0LE0RD_0LA1LA_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_641_06 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_0RE0RD_1LE0LF_1RG1LA_0RE0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_641_07 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LC0LD_1RE1RB_0RF1RG_1LD1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RC0RD_1LE1LB_0LF1LG_1RD1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_641_08 : ~halts (TM_from_str "1RB1LF_1LC1LC_0LF1LD_1RE1LD_1RC0RE_0LA1RG_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_641_09 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1LF1RF_1RG0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1RF1LF_1LG0LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_641_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RD1RC_1LE0RC_1RB1RA_---0LG_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LD1LC_1RE0LC_1LB1LA_---0RG_0RF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_641_11 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RG_1LG0LE_---1LF_1LD0LF_0LA0RG") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F G (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_641_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1LE1LD_0LF---_1LA0LA_1RC1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_641_13 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0RC_0LE0LG_1RF---_0LA1RD_0RE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_641_14 : ~halts (TM_from_str "1RB1LG_0LC0LG_---1RD_1RE1LB_1RF1LE_0LD0RF_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_641_15 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RD_1LE1RD_1RD0LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_641_16 : ~halts (TM_from_str "1RB1LG_0RC1RA_0LD0RD_1LE0RF_0LF0LE_0RA1RA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_0RD0LD_1RE0LF_0RF0RE_0LA1LA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_641_17 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD1RD_0RB---_1RF1RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_1RD1LD_0LB---_1LF1LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_641_18 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RB_0RB1LE_1LF1LC_---0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_641_19 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LE_0RE0LD_1RF1RA_1LA0LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0RE_0LE0RD_1LF1LA_1RA0RC_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_641_20 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RB_1LA1LE_0LF0LF_1LD0LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_641_21 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0RF_1RE0LE_1RF1LD_0LA---_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_641_22 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD---_1RE1RD_1LF0RE_0LF0LA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD---_1LE1LD_1RF0LE_0RF0RA_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_641_23 : ~halts (TM_from_str "1RB1LG_1RC1RC_1RD0RE_0LE---_0RF1RE_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_1LD0LE_0RE---_0LF1LE_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_641_24 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RC_0LD0LE_1RF1LE_1LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LC_0RD0RE_1LF1RE_1RE0LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
