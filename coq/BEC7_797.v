(* BEC7_797.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 797) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_797_00 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LF1LD_1LE1LC_1LC0LA_1RA1LG_---0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_797_01 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RA_1LE1RD_0RF0LE_0LD1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1LD0LA_1RE1LD_0LF0RE_0RD1RB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_797_02 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LE1LD_1RE0LG_1LA1LE_1LA0RF_---1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0111 *)
Lemma bec7_797_03 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LE1RD_1LD0RB_1LA1RE_0RA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RE1LD_1RD0LB_1RA1LE_0LA0LG_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat G C (@nil Sym) (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_797_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RF1RD_1LA1LG_0RB1RA_1LD---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_797_05 : ~halts (TM_from_str "1RB0LD_1LC---_1LD1RC_0RE0LD_0LB1RF_1RA0RG_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1RD1LC_0LE0RD_0RB1LF_1LA0LG_0LF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_797_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LC_1LA0LF_0RB1LF_1RG0RC_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_797_07 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RD0LC_0RD0RE_0LF1RG_1LF1LB_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_797_08 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_0LE1LA_0LF---_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_797_09 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_0LB1RE_1RF---_1LF0RG_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_0RB1LE_1LF---_1RF0LG_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_797_10 : ~halts (TM_from_str "1RB0LD_1LC1RA_1LD0LC_1RE0RA_0RF0RD_1LB0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_1RD0RC_1LE0LA_0LF0LD_1RB0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_797_11 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_---1LE_1LA0RG_1LB1LF_0RE1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_797_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LF1RF_1RG1RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RF1LF_1LG1LB_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_797_13 : ~halts (TM_from_str "1RB0LE_0LC---_0RA0RD_1LE1RC_1LF0LD_1RG1LE_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_797_14 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RG_1RE---_1LF1RE_1LB0LF_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1LG_1LE---_1RF1LE_1RB0RF_0LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_797_15 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LC1LF_0RF0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_797_16 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RD_1LA1RF_1RB0LA_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LD_1RA1LF_1LB0RA_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_797_17 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_1LA0RG_0LA1LE_1RC1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LF_1RA0LG_0RA1RE_1LC1LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_797_18 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0RD_1LA---_1LF0LA_0RC1LA_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_0RD0LD_1RA---_1RF0RA_0LC1RA_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B A F [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_797_19 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_0LC0LA_0RF1RC_1RA1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_0RC0RA_0LF1LC_1LA1LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_797_20 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_0RE1LF_0LF0LG_1RA0RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_797_21 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LD0LC_1RA0LC_0RF1RE_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RD0RC_1LA0RC_0LF1LE_1LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_797_22 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD1RA_1LE1LD_1LA0LG_0RB1LB_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_797_23 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0LF_0LA0RG_1LG1LB_1LC0LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_797_24 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RB_0LE0LD_1RE0RB_1LA0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1LB_0RE0RD_1LE0LB_1RA0LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
