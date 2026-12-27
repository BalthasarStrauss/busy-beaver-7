(* BEC7_037.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 37) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_037_00 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LA1LD_1RA1LG_1RF1LE_0RB0RF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_037_01 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LG1LD_0LE1RF_1RF0LE_0RF0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_037_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RD_1LA1LF_0RF0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_037_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RD_1LF0LG_0RF1LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_037_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LF1LE_1LC0RB_1RB1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_037_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1LF0RD_1RG---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_037_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE0RC_0LF0LG_1LF0LA_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_037_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RD_---0LE_1RF1LE_0RG0LA_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_037_08 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0RG_0LD1RE_0LA1RF_0RG1RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0LG_0RD1LE_0RA1LF_0LG1LD_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_037_09 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LE1LD_0RA0LB_1RF1LE_1RB0RF_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_037_10 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RF_1LE1LD_1RF0LB_---1RG_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=01 d1=01 *)
Lemma bec7_037_11 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_0RE0RD_1LF0LG_0LE1RA_1RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D B [0;1] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_037_12 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_1LF1RG_0LB0LA_---1RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_037_13 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RA1LB_---0LE_1LF0LE_1LA1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_037_14 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA0RC_---1LE_1LF0RB_0LG1LE_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_037_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_1LD1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_037_16 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_---0LE_1LF0LB_1RG1LB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_037_17 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RD0LB_1LA1RD_1LC0RF_1RE1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_1LD0RB_1RA1LD_1RC0LF_1LE1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_037_18 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LD0LC_1RE0LE_0RF0RA_1LD1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_0RD0RC_1LE0RE_0LF0LA_1RD1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_037_19 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_---0RE_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_037_20 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RD_0LA1LB_1RC0LE_0RG1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LD_0RA1RB_1LC0RE_0LG1LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_037_21 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB1RG_0LF1RE_0LA1LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_037_22 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LD0RF_1RG0RD_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_037_23 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LD0LD_1RE---_1LA1LE_0LE0LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_037_24 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD0LD_1RA1LD_0RC0RG_1LA0LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
