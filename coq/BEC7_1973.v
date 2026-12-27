(* BEC7_1973.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1973) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE---_0LE1RF_1RG0LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0RB_1LG0LF_1RC1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RG_---0LF_1RC1LG_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RG_1RE0LE_1LF1LE_0LA---_1LD1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1973_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_0LE---_1LF0RF_1LG0LD_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1973_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RA_1RE1LF_1RD1LE_1RC0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RE0LG_1LA1LF_1RG---_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LG0RC_0LA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1LG1LB_0LA1LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_1RG1LF_0LA---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_0LF1LE_1LG---_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RE_1LC0LF_1RD1RC_---0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1973_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0RA_0LE1LD_1LG1LF_0LD---_1RA0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_13 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RG_0LA0LD_0RF1RE_1LD1RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LG_0RA0RD_0LF1LE_1RD1LF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_14 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RE0RD_0LC1RD_0RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_1LE0LD_0RC1LD_0LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_15 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LF1LA_1RE1LD_0RB0RE_1LG0LA_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_16 : ~halts (TM_from_str "1RB1LA_1LC0LE_---1LD_1RA0LA_1RF1LE_1RG0RF_1LC0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_17 : ~halts (TM_from_str "1RB1LA_1LC0LG_1LE0RD_0RB0RD_1RF0LF_---1LA_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1973_18 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RG0LD_1LE---_1LF0LG_1RA1RE_0LE1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_19 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RG1RD_1RE1RD_1LF0RE_0LF0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_1LG1LD_1LE1LD_1RF0LE_0RF0RA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_20 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RD0LC_0RD0RE_1LE0LA_---1RG_0RG1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=0 d1=1 *)
Lemma bec7_1973_21 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0LF_0LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 1000%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1973_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RD_0LF---_1RG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1973_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RD_1RF0LG_0LA0RD_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1973_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RB_1RG0LF_1LE---_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
