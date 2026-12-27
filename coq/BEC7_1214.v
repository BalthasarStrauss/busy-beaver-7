(* BEC7_1214.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1214) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1214_00 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD1LG_1LE0LF_1RF1LD_1RA0RB_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1214_01 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LD0LC_0LE0RG_1LF---_1LA0LG_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1214_02 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1RC_1LE0RD_0LE0LF_1RG1LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1214_03 : ~halts (TM_from_str "1RB0LC_1LA0LE_0RD0RC_1LE1RC_0LB1RF_1RD0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_0LD0LC_1RE1LC_0RB1LF_1LD0LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C B A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1214_04 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LC_0RE1RD_1LF0RD_1LG---_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1214_05 : ~halts (TM_from_str "1RB0LC_1LC1RC_1LA0RD_0RB1RE_1LF---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_1RA0LD_0LB1LE_1RF---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1214_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LG1LD_0RD1LA_1RF1RA_---1LE_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1214_07 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG0LD_0RE0RD_1RF---_0RB1RD_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG0RD_0LE0LD_1LF---_0LB1LD_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1214_08 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LF_1LE1LA_0RC0LD_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1214_09 : ~halts (TM_from_str "1RB0LC_1RC0LB_1LD0RE_0RC0LA_1RF0RG_1LB1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RB_1RD0LE_0LC0RA_1LF0LG_1RB1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1214_10 : ~halts (TM_from_str "1RB0LC_1RC1LB_0LA1RD_1LB0RE_0RF1RE_1LC1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RB_0RA1LD_1RB0LE_0LF1LE_1RC1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1214_11 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD0RG_1LA1LD_0LF0RE_1RB---_0LB1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat D E C [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1214_12 : ~halts (TM_from_str "1RB0LD_0LC1RC_1LA0RC_0LF1LE_1LF0LG_1LA1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1214_13 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1LF_1LE0LD_1RC0LA_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1214_14 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LC_1LA1LF_0RB0LF_1RG1LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1214_15 : ~halts (TM_from_str "1RB0LD_1RC---_0RD0RA_1RE0LG_1LF1RE_0LA0LF_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0LD0LA_1LE0RG_1RF1LE_0RA0RF_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1214_16 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1RA_1LA0RF_0LG1LD_1RD1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD1LA_1RA0LF_0RG1RD_1LD1LB_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1214_17 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LB_0RB---_0LF1RE_1RG1LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1214_18 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RF_1RC0RB_1LC0LG_1RD1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1LF_1LC0LB_1RC0RG_1LD1RD_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1214_19 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD1RC_---1LA_0LF1LE_1RG1LE_0RB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1214_20 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RA_1LB1LD_1LA1LF_---0LA_0RB1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1214_21 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_0RB1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1214_22 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LB_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1214_23 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF1LG_1LA0LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1214_24 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LE1RF_0LF1LA_1RD1RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
