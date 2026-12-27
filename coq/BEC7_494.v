(* BEC7_494.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 494) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_494_00 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD---_1LD1LE_0LA1LF_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_494_01 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LB0LE_---0RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RB0RE_---0LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_494_02 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD1RG_1LE1RD_0LA0LE_1RC0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD1LG_1RE1LD_0RA0RE_1LC0LC_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_494_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD1RA_1LE0RD_0LE0LC_1LC0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD1LA_1RE0LD_0RE0RC_1RC0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=101 *)
Lemma bec7_494_04 : ~halts (TM_from_str "1RB1LB_0RC0RD_1LA1LF_1RE0RC_1LA0RE_0LC1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_494_05 : ~halts (TM_from_str "1RB1LB_0RC1RB_1LD1RF_1LE0RE_1RB0LE_---1RG_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LB_1RD1LF_1RE0LE_1LB0RE_---1LG_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_494_06 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD0RC_1RE1RG_1LF1RE_1RG0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD0LC_1LE1LG_1RF1LE_1LG0RF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_494_07 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_0LE1RF_0RB---_1LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_494_08 : ~halts (TM_from_str "1RB1LB_1RC1LB_0LD0RC_1RB1LE_0RA0LF_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_494_09 : ~halts (TM_from_str "1RB1LC_0LA0LF_0LD---_0RE1LD_1LA0LF_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_494_10 : ~halts (TM_from_str "1RB1LC_0LA0RB_0RD1LF_1LE0RC_0LF---_1RG0LE_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_494_11 : ~halts (TM_from_str "1RB1LC_0LB1LA_1RD1LF_1RE1RD_1LF---_1LB0RG_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_1LD1RF_1LE1LD_1RF---_1RB0LG_0LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_494_12 : ~halts (TM_from_str "1RB1LC_0LC0LE_---1LD_1LA0RE_0RD1RF_1RD0LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_494_13 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_0LF1RB_1LG1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_494_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1LD_0LE0RB_1LC0LF_---1LG_1RF1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_494_15 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_0RF1RE_---0RD_1LG0RF_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_0LF1LE_---0LD_1RG0LF_0RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_494_16 : ~halts (TM_from_str "1RB1LC_1LC---_1LD1RC_1LE0LD_0RF1RA_0RG1RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_494_17 : ~halts (TM_from_str "1RB1LC_1LC---_1RG1RD_1LE1RD_0LF0LE_1RF0RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1LG1LD_1RE1LD_0RF0RE_1LF0LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_494_18 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LC1LA_1RF0RE_0LD1RE_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LD_0RC1RA_1LF0LE_0RD1LE_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_494_19 : ~halts (TM_from_str "1RB1LC_1RC1LB_1LD0LF_0LB1LE_---1RA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_494_20 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_1LB0RG_0LF0RF") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_494_21 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_1LF0RE_0RF0LG_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_494_22 : ~halts (TM_from_str "1RB1LD_1LC1LG_1RA0LB_1RE1LD_0LF0RE_0RD0LA_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_494_23 : ~halts (TM_from_str "1RB1LD_1RC---_0LC0LD_1RE1LD_1RA0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_494_24 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD1LC_1RE0RD_0LA1LF_---0LB_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
