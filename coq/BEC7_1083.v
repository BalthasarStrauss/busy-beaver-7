(* BEC7_1083.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1083) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1083_00 : ~halts (TM_from_str "1RB0LC_1RC0LF_0RD0LD_1RE1LG_0LB0RE_1LA1LC_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1083_01 : ~halts (TM_from_str "1RB0LC_1RC0RA_0LD0RE_0RA1LD_0RF1RB_1RG---_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_0RD0LE_0LA1RD_0LF1LB_1LG---_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1083_02 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD0RA_1LE1RD_0LF0LE_1LB1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD0LA_1RE1LD_0RF0RE_1RB1RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1083_03 : ~halts (TM_from_str "1RB0LD_1LC0LB_0RE1RA_1LB1RD_1RG1RF_0RG---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RB_0LE1LA_1RB1LD_1LG1LF_0LG---_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1083_04 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RC1LB_1LE---_1RF0LD_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1083_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LG1LC_0LA1RF_0LC---_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RG1RC_0RA1LF_0RC---_0LF0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1083_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA1RF_1LD1RE_1RF1LG_0RB---_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1083_07 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0LE_---1LC_1LB1RF_0RG0LC_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1083_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD0RB_0LE1RD_1LA1LE_0LG0RF_1RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1083_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_0LA1LE_1LA1LG_1RC0RC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LB_0RA1RE_1RA1RG_1LC0LC_---1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1083_10 : ~halts (TM_from_str "1RB0LE_0LC1LF_1RD1RC_1LA0RC_0LA1LD_1RG1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RF_1LD1LC_1RA0LC_0RA1RD_1LG1LF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1083_11 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0LF_1LA1RE_1RC1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1083_12 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LA0LA_1RF0LA_1LD1RG_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RA0RA_1LF0RA_1RD1LG_0LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1083_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1LD_1RA---_1LA1LE_0RB1RG_1RE0RB") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1083_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RE1RD_---1RC_1LF1RA_1LG0RB_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_0LE1LD_---1LC_1RF1LA_1RG0LB_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1083_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LB1LD_1RA1LG_1LA1LE_0RB1RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1083_16 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RD0LB_1LA0RE_0RD1RC_1LC0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1083_17 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RB1LC_---1RA_1RG1LF_1LE1LA_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1083_18 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LA_1RC1LD_1RF0LG_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1083_19 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1RF_1LE0LA_0LF0RA_0RB1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD1LF_1RE0RA_0RF0LA_0LB1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F E [1] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1083_20 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF0LB_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1083_21 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1LF1LC_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1083_22 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD0RD_1LE1RD_---0RF_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LC_1LD0LD_1RE1LD_---0LF_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1083_23 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD0RD_1LE1RD_---1RF_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LC_1LD0LD_1RE1LD_---1LF_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1083_24 : ~halts (TM_from_str "1RB0LF_0LC---_0RC0RD_1LE1RD_1RF1LA_1LG1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
