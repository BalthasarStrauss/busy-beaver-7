(* BEC7_382.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 382) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_382_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_1RC0LE_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_382_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RE_1LG1LE_0LF1RC_1LC1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_382_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_---1LE_1RC0LF_1RG1LF_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_382_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1LA1LE_0LF0RB_1LC0LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_382_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1RG1LE_1RD0LF_1LD0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_382_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_0LC1LE_1LE0LA_---1RG_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_382_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_0LE1RD_1RB1LC_0LG1LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_382_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD1RE_0LE0LG_1RC1RF_1LD---_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_382_08 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RC_1RF1LE_1LF---_1LB0LG_0LD0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_382_09 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD0RF_1RA0LA_0RF1LG_0RC---_1LB0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_382_10 : ~halts (TM_from_str "1RB1LB_0LC1LF_1LA0LD_0LE0RF_1LC---_1RG1LF_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_382_11 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD1RC_1LE0LD_0RF1RC_1RA1RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD1LC_1RE0RD_0LF1LC_1LA1LE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_382_12 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LA0LF_1RE1LD_0RB0RE_---1LG_0LC0RE") c0.
Proof. solve_bec7_vm 1000%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_382_13 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RB_0LF1RB_1LG1LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_382_14 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RB_0LF1RB_1LG1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_382_15 : ~halts (TM_from_str "1RB1LC_0RC1RD_0LC1LA_1RE0RF_0LF---_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LD_0RC1RA_1LE0LF_0RF---_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_382_16 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LD_1LE1LD_1RF0LE_0RF0RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_382_17 : ~halts (TM_from_str "1RB1LC_1LA0LG_0LD1LE_1LE---_1RF1LD_0RF1RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_382_18 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_1RE1RC_1RF---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_1LE1LC_1LF---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_382_19 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LD_1LE1LD_1RF0LE_0RF0RG_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_382_20 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1LF_0LA1LE_0LG1RC_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_382_21 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1LD_0LE0RD_0LC---_0RG0RF_1LG0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_382_22 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0RF_---1RB_1LB0LE_1RG0RC_0LA1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_382_23 : ~halts (TM_from_str "1RB1LD_0LC0RB_0RD1LC_0LE1LD_1RA0LF_---1LG_1RF1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_382_24 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---1RF_1LB1LG_0LF0RG") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
