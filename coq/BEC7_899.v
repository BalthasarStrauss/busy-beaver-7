(* BEC7_899.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 899) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_899_00 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD---_---1LE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD---_---1RE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_899_01 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RG_0LA0LD_0RF1RE_1LD1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0LG_0RA0RD_0LF1LE_1RD1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_899_02 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RD_1RE1RD_1LF0RG_0LF0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0LD_1LE1LD_1RF0LG_0RF0RA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_899_03 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA---_1LE0RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA---_1RE0LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_899_04 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LB1RE_---0RC_0RF0LD_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RB1LE_---0LC_0LF0RD_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_899_05 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD1RB_1RE1LF_0LA0RE_1LD0RG_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_899_06 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LD---_1RE1RD_1LF0RE_0LF0LA_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0RD---_1LE1LD_1RF0LE_0RF0RA_0LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_899_07 : ~halts (TM_from_str "1RB1LB_0LC---_0LA1LD_1LE1LC_1RF1LE_0RG0RF_1RC1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_899_08 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE0LG_1RF1LB_1RC1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_899_09 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE1RD_0RA1LF_1LE0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_899_10 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1RC1RE_1LF0LG_0RA1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_899_11 : ~halts (TM_from_str "1RB1LC_0LA1LE_1LD0LG_1RE0LC_1RF0LE_0RF1RA_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_899_12 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_1LE1LA_1LF1LE_1RC0LE_0RC1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_899_13 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RC_1LE0RG_0LA0LF_0LB---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LC_1RE0LG_0RA0RF_0RB---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_899_14 : ~halts (TM_from_str "1RB1LC_1LA0LC_0LB0RD_1RE1RF_1LC1RG_---0RG_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_0RB0LD_1LE1LF_1RC1LG_---0LG_0LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_899_15 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LG_1LE0LF_1RF1LE_1RB0RF_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_899_16 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RA0LC_---1LE_0LA0LF_1RG0RF_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1LA0RC_---1RE_0RA0RF_1LG0LF_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_899_17 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RD_0LF1RB_1LE1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_899_18 : ~halts (TM_from_str "1RB1LC_1LC1RG_---0LD_1LE1LD_1RF0LE_0RF0RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_899_19 : ~halts (TM_from_str "1RB1LC_1RC0LE_0LD0RF_1LE0LA_1LB0LG_0RC1RB_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_899_20 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RG_1LA0LE_1LD0LF_0LD1LA_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_899_21 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LD0LG_1LE0LA_1RF1LE_0RB0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_899_22 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_1RG---_0LG0LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_899_23 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RB_1LA0LF_1RC0RE_1LA1LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_899_24 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LD0LC_1RE1LG_1RA1RF_0RE---_0RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1RD0RC_1LE1RG_1LA1LF_0LE---_0LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
