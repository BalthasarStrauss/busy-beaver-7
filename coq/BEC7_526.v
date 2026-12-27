(* BEC7_526.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 526) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_526_00 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LA0LD_1LE---_1LF1RF_0RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_526_01 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF0RD_1RA0LE_1LF1LD_1LG0LD_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_526_02 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RD0LC_0RE0LG_1RA0LF_1LE1LD_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_526_03 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RF0LD_1LE---_0RF1LE_0LA0RG_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_526_04 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RD1RC_1RE1RG_1LF1RE_0LA0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LD1LC_1LE1LG_1RF1LE_0RA0RF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_526_05 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE1LG_0RE0RB_1RE0LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_526_06 : ~halts (TM_from_str "1RB1LA_1LC1LF_1RD1LB_1RE0RD_1RF---_1RA0RG_0LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_526_07 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LA1RB_---1LE_1LF0LD_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_526_08 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RB_0LA1RE_1RG0RF_0LD0RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD0LB_0RA1LE_1LG0LF_0RD0LC_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_526_09 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LC1LD_0LF1RE_---0LA_1RG0LD_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_526_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_1RE1RB_1LG1LF_---0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_526_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LG_1LA1LE_0RG0LF_0LC---_0RF0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_526_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_0RG1LF_0RG---_0LA1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_526_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RB1LF_0RG---_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_526_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LG1RE_0LF---_0LA1LC_0RF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_526_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RA_0LF1RE_1LF---_0LG1LC_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_526_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RE_0LF1LC_0LA1LA_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_526_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1LF0LE_1RA0LG_0LE1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_526_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE0LG_1LF0LD_1LA1LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_526_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RF_1LD0LE_1RC1LE_1LF0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_526_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RG_0LE0LC_1LF0LD_1RA1LD_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_526_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0LG1LE_1RD0LF_0RC1LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_526_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA0LE_0RE1LF_1LG---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_526_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA1LE_0LC1LF_0RA---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_526_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_0LE1LD_1LF0LE_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.
