(* BEC7_589.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 589) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_589_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RD_1RC1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_589_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RF1LD_1LG---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_589_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RG1LF_0LE---_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_589_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RF_1LG1LE_0LD0LF_0RC---_1RA0LE") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_589_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LD_0LE0RA_1LF---_1LA1LG_0LC0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_589_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RE_0RE0RC_1LF0LA_0LE0LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_589_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF1RF_0RC1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_589_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1LA1LE_0LC0RF_0RG1LE_---1LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_589_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA0LE_1LC0RC_0LG0RD_1LC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_589_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA0LE_1LC1RD_0LG0RD_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_589_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_1LF0RA_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_589_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG0LE_0RG1LF_1LE---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_589_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_0RE1LF_1LB---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_589_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_1LG1RE_---0LC_0LD1RA_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_589_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LG1LE_0LF0LF_1LD0LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_589_15 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA1RG_1RE1RD_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA1LG_1LE1LD_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_589_16 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0LA_0RE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0RA_0LE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_589_17 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LA_0LB---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1RA_0RB---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_589_18 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LA_1RE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1RA_1LE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_589_19 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RG_0LA0LD_0RF1RE_1LD1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LG_0RA0RD_0LF1LE_1RD1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_589_20 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD1LF_1RE---_0LA0LE_0RG1RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD1RF_1LE---_0RA0RE_0LG1LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_589_21 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RE_1LE0RD_0LE0LA_1RG1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0LE_1RE0LD_0RE0RA_1LG1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_589_22 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1RC_0LE0LD_1RE1RF_0LA---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD1LC_0RE0RD_1LE1LF_0RA---_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_589_23 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD---_0RE0RF_1LF0RE_0LF0LA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD---_0LE0LF_1RF0LE_0RF0RA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_589_24 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_1LF1LF_1LD1LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
