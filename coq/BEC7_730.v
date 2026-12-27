(* BEC7_730.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 730) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_730_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_1LE0LF_0RD0LE_1LG---_1RA1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_730_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA1LE_0LC1RC_0LG0RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_730_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA1LE_0LC1LF_0RA---_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_1LB1LE_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG0LE_0RG0RF_1LA---_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1RC0LF_0RE---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_730_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1RA1LE_0LF0RD_1LC0LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LE_1LD0LA_---1RF_0RG0RF_1LG0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_730_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1RE1LD_1LG1LF_1LE0LF_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_730_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_1LG1LE_0LC0LF_0RE1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_730_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RE_0LF0LE_1LF1RC_1LA1LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_11 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD---_1LE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD---_1RE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_12 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD---_1RE0LE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD---_1LE0RE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_13 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD0LE_1LB---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD0RE_1RB---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_14 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RE_1LE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LE_1RE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_15 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD0RG_1LE1RD_0LA0LE_---1LB_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD0LG_1RE1LD_0RA0RE_---1RB_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_16 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD1RG_1LE0RD_0LE0LA_1RD1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD1LG_1RE0LD_0RE0RA_1LD1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_17 : ~halts (TM_from_str "1RB1LA_1RC1LB_1LD0RG_1RE1RD_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RB_1RD0LG_1LE1LD_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_18 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RE_0LE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LE_0RE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_19 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RG_1RE1RG_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LG_1LE1LG_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_20 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LB---_1RE0RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RB---_1LE0LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_21 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC0LA_1RE0RF_0LD---_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC0RA_1LE0LF_0RD---_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_22 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1RE0RC_1LF1RE_0LA0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD0LG_1LE0LC_1RF1LE_0RA0RF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_730_23 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LD---_0RE1RD_1LF1RE_0LA0LF_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0RD---_0LE1LD_1RF1LE_0RA0RF_0LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_730_24 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0RE_1LF1RE_0RC0LF_1LG1RF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0LE_1RF1LE_0LC0RF_1RG1LF_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
