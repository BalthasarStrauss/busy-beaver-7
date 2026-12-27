(* BEC7_346.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 346) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_346_00 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1RB_0LE0LD_1RF1LD_0RA0RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD1LB_0RE0RD_1LF1RD_0LA0LE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_346_01 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1RA_1LE0LD_1LA0RF_1RE0LB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1LA_1RE0RD_1RA0LF_1LE0RB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_346_02 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_1RE1RD_1LF0RE_0LF0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0LG_1LE1LD_1RF0LE_0RF0RA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_346_03 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RG_0RE1RD_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LG_0LE1LD_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_346_04 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0RE_0LE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_1LD0LE_0RE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_346_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE---_1LF1LG_1LD0LE_0LF1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_346_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE0LF_0RF1LA_1LG---_1LD1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_346_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1RC0LF_1LG1LA_1LC1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_346_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LB_1LF0LE_1LG1RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_346_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LE_1LF0LE_1RA1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_346_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LG_1LF1LG_1LA1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_346_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LF_0LF0LG_1RA0RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_346_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RB_1LF0LG_1RA0RD_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_346_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0RE---_0LF1LE_1LG0LD_1RA0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_346_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RD1LE_1RA0LF_1LE0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_346_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1RD_1LE0LG_1RG0LF_1LD---_0LD1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_346_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RG1LD_0LE1LF_0LF0LE_1RA0RG_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_346_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_0LG0LF_0RF1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_346_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1RB0LF_---1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_346_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RD0LE_1LA0LF_1LG1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_346_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_1LA1RF_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_346_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RB0LE_1LC0LF_1LG1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_346_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RB0LE_1LG0LF_1LE1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_346_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RD1LD_1RB0LE_1LG0LF_0RG1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_346_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1LE1LA_0LF0RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
