(* BEC7_147.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 147) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_147_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LB1LG_0RF1LD_0LE1LA_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_147_01 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LE1LD_0LC0LF_0LF---_1RA0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_147_02 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1LD_0LE0LB_1LC0LE_1RA1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_147_03 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD1RC_1LG0LE_---1LF_1LC0LD_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_147_04 : ~halts (TM_from_str "1RB0RB_0LC0RE_1RA1LD_1LC0LF_1LB0RB_1LD0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_147_05 : ~halts (TM_from_str "1RB0RB_0LC1LE_1LE0LD_1LE1LG_1RF1LC_1RA0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_147_06 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LD_1LE0LC_1LF1LC_1RG---_0RA1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_147_07 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LF0LD_0LE0LF_1LF0LG_1RA1LC_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_147_08 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_1LE1LF_1RC---_1LG0LF_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_147_09 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA1LE_1RE0RF_0LF1LG_0LA---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_147_10 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE0LG_0RF---_1RG0RA_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE0RG_0LF---_1LG0LA_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_147_11 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RA1LE_1LF1RG_1LA1LE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LA1RE_1RF1LG_1RA1RE_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_147_12 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE0LG_0RF0RE_1LG0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE0RG_0LF0LE_1RG0LB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_147_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD1LC_0RE0LG_1LA---_1LC0RF_0LE1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_147_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_0RD0LC_0LB1RE_1LB---_1RB1RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_0LD0RC_0RB1LE_1RB---_1LB1LG_1RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_147_15 : ~halts (TM_from_str "1RB0RB_1RC1RB_1RD---_0RE0LF_1LF1RD_0LD0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1LD---_0LE0RF_1RF1LD_0RD0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_147_16 : ~halts (TM_from_str "1RB0RC_0LA1LA_1RD0RG_1LE1RD_0RF0LE_0LD1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RA_1LD0LG_1RE1LD_0LF0RE_0RD1LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_147_17 : ~halts (TM_from_str "1RB0RC_0RC0RG_0RD1RC_1LE1RD_0LF0LE_1RA1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LG_0LD1LC_1RE1LD_0RF0RE_1LA1RF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_147_18 : ~halts (TM_from_str "1RB0RC_1LC---_1LD1RA_1LE0RA_1LF1RE_0RG0LF_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1RD1LA_1RE0LA_1RF1LE_0LG0RF_1RE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_147_19 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RE0LD_1LC0LC_1LD1RF_1RA0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_0LE0RD_1RC0RC_1RD1LF_1LA0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_147_20 : ~halts (TM_from_str "1RB0RC_1LC0RD_1LF1LA_---1RE_1RC0RE_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LD_1RF1RA_---1LE_1LC0LE_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_147_21 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RE0LD_0LC---_1LB1RE_1RG0RF_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_0LE0RD_0RC---_1RB1LE_1LG0LF_0LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_147_22 : ~halts (TM_from_str "1RB0RC_1LC1LF_0RA1RD_1RA0LE_1LD1LE_1LG1LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_147_23 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RC_1LE0RD_0LE0LF_1RG1LF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_147_24 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_0LF1LE_---1LC_1LB0LD_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
