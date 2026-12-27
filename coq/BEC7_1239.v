(* BEC7_1239.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1239) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1239_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LF1LC_0LD0RA_1LA0LG_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1239_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LF1LE_0LF1RB_1LG0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1239_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1LF1LD_1RG---_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1239_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LD_1LF1RE_1LC0RE_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1239_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_---1LE_0LF1LA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1239_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1LA1LE_0LF1RA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1239_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_---1LE_0LF1RA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1239_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LC1LE_0LF1RA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1239_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RD_0LA1LE_0LF1RC_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1239_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1LF0LE_1LA0LG_0LE0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1239_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF1RE_0RC1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1239_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1RG1LE_0LG0LF_0RE---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1239_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1RA1LE_0LC0LF_0RD---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1239_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1LE0LF_0RB---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1239_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1RC0LF_1RC---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1239_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE0RD_1LF---_0LG1RF_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1239_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RE_1LE1LB_1LA0LF_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1239_17 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD---_1RE1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD---_1LE1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1239_18 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RG_0LD0LA_1RF1RE_1LD0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LG_0RD0RA_1LF1LE_1RD0LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1239_19 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD---_0LE1RG_0LE0LA_1RG1RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD---_0RE1LG_0RE0RA_1LG1LF_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1239_20 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0LE_1LA0RG_1LC1LF_---1LC_0RD1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1239_21 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RG_0RE1RG_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LG_0LE1LG_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1239_22 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RG_1RE---_1LF0RE_0LF0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LG_1LE---_1RF0LE_0RF0RA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1239_23 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD1RC_1LE---_0RF0RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD1LC_1RE---_0LF0LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1239_24 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD1RD_1RE1RC_1LF1RE_0LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD1LD_1LE1LC_1RF1LE_0RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
