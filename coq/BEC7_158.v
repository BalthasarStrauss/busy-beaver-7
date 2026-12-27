(* BEC7_158.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 158) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_158_00 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LE1LE_1LG1RF_0LA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_158_01 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_---1RE_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1000 *)
Lemma bec7_158_02 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RB_0LF0LA_1LD0LG_1RE0RA_---0LC") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;1;1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_158_03 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0RC_0LA1LD_0RD1LF_1LD0LB_1LD---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_158_04 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0RC_0LA1LD_0RD1LF_1RD0LB_1LD---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_158_05 : ~halts (TM_from_str "1RB1LE_1RC1LE_0RD0LA_1LB0RC_0LB1LF_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_158_06 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RD0RD_1RE1LD_0LA0RE_0LB1LD_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_158_07 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RE1LD_0LC0LG_1RA0RB_1LE0LD_1LF---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F B (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_158_08 : ~halts (TM_from_str "1RB1LF_0LC1LB_1RD1LC_0RE0RD_1LA1RE_0LG0LB_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_158_09 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1LB_1LE1LC_1RC---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_158_10 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD0RB_1RE1RB_1LF---_0LA0LG_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_158_11 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_1RC1LC_1LA1LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_158_12 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RE0LD_0LC1LB_1RF0RE_0RG1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LE0RD_0RC1RB_1LF0LE_0LG1RC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_158_13 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LC1LD_0RE1LA_0RG1RD_1RB---_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RC1RD_0LE1RA_0LG1LD_1LB---_0RF1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_158_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_0RC0RA_1RC1RB_0RB0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA0RD_0LC0LA_1LC1LB_0LB0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_158_15 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD---_1LB1LE_0RF0LB_0RG1RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RB_1RD---_1RB1RE_0LF0RB_0LG1LF_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_158_16 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RB_0LA0LE_0LF1LB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_158_17 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD---_1LE1RD_1LF0LE_0RB0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD---_1RE1LD_1RF0RE_0LB0LG_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_158_18 : ~halts (TM_from_str "1RB1LG_0LC---_1RF0RD_1LE1RD_0LC0LE_0RG1RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LF0LD_1RE1LD_0RC0RE_0LG1LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_158_19 : ~halts (TM_from_str "1RB1LG_0LC0RE_1RD1LC_1LF1RB_0RD0RE_0LG---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_158_20 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LE0LD_0LC---_1LA1LE_0RB0RF_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_158_21 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LA_1LE---_1LF1RB_0LD0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_158_22 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD1RB_1LE0LG_0LF0LD_0LG---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_158_23 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD0RB_1LE1LA_---0LF_1RC0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_158_24 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RE1RD_0LG1RC_1LF1RE_0LA0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0LE1LD_0RG1LC_1RF1LE_0RA0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
