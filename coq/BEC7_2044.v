(* BEC7_2044.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2044) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LC0LE_1RE1LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RE1LF_0LA1LE_0LE0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LB1LE_1LG0LF_0RE1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE1LF_0LA1LE_1LG0LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RC1LE_0LG0LF_0LA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RD1LE_1RC0LF_---1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_0LF1LE_1LG---_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_0LF1LE_1RB1LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RE_0LE0LF_0RC1LD_1LA1LG_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_09 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD---_1RE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD---_1LE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_10 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD1RC_0LE0LD_1RE1RF_0LA---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD1LC_0RE0RD_1LE1LF_0RA---_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_11 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD1RC_1LE0RD_0LE1LF_1RA1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD1LC_1RE0LD_0RE1RF_1LA1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_12 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LD1LF_1LE---_1LC0LA_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_13 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD---_0LA0RE_1LF1RE_1LG0RF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_1RD---_0RA0LE_1RF1LE_1RG0LF_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_14 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LD1RC_0LG0LA_1RF1LE_0RB0RF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_15 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_1LE1RB_1RA---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2044_16 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF0RD_1RA0LE_1LF1LD_0LG0LD_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2044_17 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE1LF_1RF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_18 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LG1LD_0LE1RB_0RE0RB_1RE0LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_19 : ~halts (TM_from_str "1RB1LA_1LC1RG_---1RD_0RE1RD_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_---1LD_0LE1LD_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2044_20 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD1RG_0RE1RD_1LF1RE_0LA0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD1LG_0LE1LD_1RF1LE_0RA0RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2044_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_0LF---_1RG1LE_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_2044_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1LE_1RA1LA_0LG0RF_0LE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2044_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_1RE0RA_1LG1LF_---0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2044_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LB1LE_0LF1LA_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
