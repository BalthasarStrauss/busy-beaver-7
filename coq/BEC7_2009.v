(* BEC7_2009.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2009) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD---_1LE0RF_0LG1LF_0LE0LB_1LA0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2009_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0RC_0LE0RC_0LF1LE_0LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_02 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_1LD1LE_0LF---_1RG0LF_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_03 : ~halts (TM_from_str "1RB1LA_0RC0RE_1RD0LD_1RE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1LD0RD_1LE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_2009_04 : ~halts (TM_from_str "1RB1LA_0RC1RG_1LD---_1RE0LD_0RE1LF_0RB0LA_1LG1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_05 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0RE1RG_1LF0RE_0LF0LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_1LD1LC_0LE1LG_1RF0LE_0RF0RA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_06 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LA1LD_1LA1LG_1RF1LE_0RB0RF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_07 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LA0LD_1LE0RC_0RF---_0RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_08 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RG1LD_1RE0LE_1RF1LE_---0LA_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_09 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE0LD_1RE---_1RA0LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_10 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE1RD_0RD0RB_1LG0LA_1RD0LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2009_11 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_1LE0RA_1RF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD1RC_1RE---_1LF0RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_0LD1LC_1LE---_1RF0LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_13 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LF0RD_1LE1RD_0LC0LE_1RF0RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0RF0LD_1RE1LD_0RC0RE_1LF0LB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_14 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD1RG_0RE1RD_1LF1RE_0LA0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1LD1LG_0LE1LD_1RF1LE_0RA0RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2009_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RD_0LG1LF_---1RA_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2009_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_0LE1LD_1RF0LG_1RB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_2009_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LF1LC_0LD0RA_1RA1LG_0RB---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2009_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LG1LC_1LF0RA_0LD0RC_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2009_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_0RB0LF_1LG---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RE_1LE1LC_1LF1RC_1LG---_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2009_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1LF1LD_1RF1RG_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2009_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RG1LF_0RG---_1LC1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2009_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1RA1LE_0LF0LD_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2009_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LG_---1LE_0LF0RA_1LA0LG_1LF1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
