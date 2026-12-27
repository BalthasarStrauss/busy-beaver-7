(* BEC7_2001.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2001) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2001_00 : ~halts (TM_from_str "1RB0LA_1LC---_0RC1LD_0RE0LG_1RF1RE_1LG0RD_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LC1RD_0LE0RG_1LF1LE_1RG0LD_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2001_01 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0LB_1RF0RG_1LA1RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0RB_1LF0LG_1RA1LF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2001_02 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LD1LA_1LG1LE_---0RF_1LC0RB_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_0RD1RA_1RG1RE_---0LF_1RC0LB_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2001_03 : ~halts (TM_from_str "1RB0LB_0RC1RA_1LD1RF_1LE0RE_1RB0LE_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LA_1RD1LF_1RE0LE_1LB0RE_---1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2001_04 : ~halts (TM_from_str "1RB0LC_0LB1LA_1RD0LF_1RE0LD_0RE0RA_0LG1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2001_05 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LG_0RE1RA_1RF0RD_1LC---_0RF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2001_06 : ~halts (TM_from_str "1RB0LC_0RC1RB_0RD1RF_1RE---_1LF0RA_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_0LD1LF_1LE---_1RF0LA_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2001_07 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LE_1RA---_1LG1LA_1LA0RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2001_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LB_1RE0LC_1RB1RG_1RB1RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1RB_1LE0RC_1LB1LG_1LB1LE_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_2001_09 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LA_1RE0RF_1RB1RC_---1RA_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD0RA_1LE0LF_1LB1LC_---1LA_1LB1RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2001_10 : ~halts (TM_from_str "1RB0LC_1LC1RC_1LA0RD_0RB1RE_1RF---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_1RA0LD_0LB1LE_1LF---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2001_11 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RE1LA_1LE0LG_1RF1LE_0LC0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2001_12 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LF1LA_1LE---_0LB0LE_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2001_13 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RB1RA_1LA1LE_1LA1LF_0LG---_1RB1LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat D C B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2001_14 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA---_0LE0RD_0RF1LC_1RD1LG_1LF1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_2001_15 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LA0RF_1LF1LE_0LB---_0RC---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2001_16 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LG1LC_0LA1RF_0LC---_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RG1RC_0RA1LF_0RC---_0LF1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2001_17 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0LC_---1LC_1RF0LE_0RF0RG_0LA1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2001_18 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LD1RC_1LA0LD_1RA0RF_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RD1LC_1RA0RD_1LA0LF_1LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2001_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RG0RF_0RA---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LG0LF_0LA---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2001_20 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_1LG1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2001_21 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RG1LD_1RA1LA_---0LF_1LB0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2001_22 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LB_0RB1LG_1RF1LE_0LD0RF_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2001_23 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0LG_1LA1LF_1RC1LE_0RE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2001_24 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RC_0LD0LE_1LF1LA_1RG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LC_0RD0RE_1RF1RA_1LG---_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
