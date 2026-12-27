(* BEC7_432.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 432) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_432_00 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LG0LF_1LE---_1RD1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_432_01 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_0RE1LF_0LF---_1RG0RA_1RB0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_432_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1RA1LB_1LA1LE_0RB1RA_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_432_03 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LA0RD_1RC1RD_0LG1LF_1LC1LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RA0LD_1LC1LD_0RG1RF_1RC1RF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_432_04 : ~halts (TM_from_str "1RB0LE_1LC1RG_---0LD_1LE0LC_1RF1LA_1RG0RF_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_---0RD_1RE0RC_1LF1RA_1LG0LF_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_432_05 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RG_1LE1RC_0LA0RF_1LD1RC_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LG_1RE1LC_0RA0LF_1RD1LC_0RF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_432_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RA0LA_1RF1LF_0RG1LB_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_432_07 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1RF0LG_1RG1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_432_08 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LE_0RA0LF_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_432_09 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RF0RA_1LF1LA_1LG0LA_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_432_10 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1LF0LD_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_432_11 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RA1LD_0LE1LD_1RA0LA_0LG---_1RE1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_432_12 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RE1LD_1LC1LA_1RG1RD_---0LG_1LB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_432_13 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0LE1LA_1LB0RE_1RE0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_432_14 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD0LB_1LA1LD_1LA0RE_0LG0RF_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_432_15 : ~halts (TM_from_str "1RB0LF_0LC1RG_---1RD_1RE0LB_1LA1LE_0LE1LD_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_432_16 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_0LE1LG_1RF1LC_0LG---_1LD0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_432_17 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_0RE1RB_1RC1RG_0LA1LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LE_0LE1LB_1LC1LG_0RA1RC_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_432_18 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1LC_0LE0RD_1RB1LF_0LG0LC_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C D C [1;0] [0;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_432_19 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1LE_1RA0RA_0LE1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_432_20 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1LE_1RC0LA_1LG1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_432_21 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA1LD_1RE0LG_0RB1RE_1LA1LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_432_22 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_0LE0RD_1RC1LA_1LB0LG_0RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_432_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF0LE_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_432_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RF1LE_1LG0LA_1RC1LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
