(* BEC7_1265.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1265) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1265_00 : ~halts (TM_from_str "1RB0LC_1LC---_1RF0LD_0LE1LC_1RF1LA_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1265_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LG1LD_0RD1LA_1RF1RA_---0LC_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1265_02 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LD1LC_0LE1LA_1LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1265_03 : ~halts (TM_from_str "1RB0LD_0LC1RF_---0LD_0LE1LG_1LA1LE_1LA0RF_1RE1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1265_04 : ~halts (TM_from_str "1RB0LD_1LC0LC_1LE1RA_0LA0RB_1LA0RF_1RE1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RC_1RE1LA_0RA0LB_1RA0LF_1LE1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1265_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0LD_1LA1LD_0RB1RA_0LG---_1RG0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1265_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1RD_1LA1LD_0RB1RE_0RD1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1265_07 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LC_1LE1LA_1RF---_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1265_08 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LD0LC_1RE1LA_1RF0RE_---1LB_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_1RD0RC_1LE1RA_1LF0LE_---1RB_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1265_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RB_0RE0LA_1RF0RB_1RG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD1LB_0LE0RA_1LF0LB_1LG---_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1265_10 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_0LF1LC_1LB0RA_1LB---_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1265_11 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LA0RD_0RC1LE_1LA0LF_1LB0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1265_12 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD---_0LA1LE_1LA0RF_1RE1RF_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_0RD---_0RA1RE_1RA0LF_1LE1LF_1RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1265_13 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RB_0LE1RE_0LF0LD_---1LC_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA0LB_0RE1LE_0RF0RD_---1RC_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1265_14 : ~halts (TM_from_str "1RB0LE_0LC0LD_1RE1LA_0LC1LD_1RF1LG_1LD0RF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1265_15 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_1RF1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1265_16 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB0RA_1LA1LE_0RB1RG_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1265_17 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RF1LD_0LE1LA_0LF0LG_1RG---_1LB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1265_18 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LA_0RE1RD_1LF0LA_1LA0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RA_0LE1LD_1RF0RA_1RA0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1265_19 : ~halts (TM_from_str "1RB0LE_0RC1RC_0LD1LC_1RE1LG_1RF0LF_1LB0RF_---1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1265_20 : ~halts (TM_from_str "1RB0LE_1LC1LG_1LD0RC_1RE0LF_---1RC_0LG1LA_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1265_21 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LD0LC_1RA0RG_0LA0RF_1RG---_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RD0RC_1LA0LG_0RA0LF_1LG---_0LD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1265_22 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD1RC_0RB0LD_1LC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD1LC_0LB0RD_1RC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1265_23 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RA_1RE0LD_0LF0RG_0RC1LC_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LA_1LE0RD_0RF0LG_0LC1RC_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1265_24 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LC_0LG1RA_1LA1LE_0RB1RA_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
