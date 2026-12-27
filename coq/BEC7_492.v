(* BEC7_492.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 492) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_492_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LB0LE_1RA0LF_---1RG_0LG1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_492_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RA0LE_1LA0LF_1LG1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_492_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_0LE0LF_0LC1LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_492_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_0LG0LF_1LD1LD_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_492_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_1LC0LF_1LG1LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_492_05 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RG1RD_1LE0RD_0LE1LA_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LF_1LG1LD_1RE0LD_0RE1RA_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_492_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1LE1RE_1LF0LF_1RA1LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_492_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE1LA_0LF0RA_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_492_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE---_0LF0RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_492_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RB_1RC1LE_0LA0LF_0LG---_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_492_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE1RB_0LA0LF_0LG---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_492_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD0LA_1LD0LE_1LF1RD_1LG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_492_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD0LE_1LC1LD_1RF1LE_0LA0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_492_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD0RF_1LD0LE_0LA1LE_---0RG_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_492_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD1RA_0LE0LA_0LF0LD_1LG---_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_492_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LF_---0LF_1RC1LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_492_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE1LF_0RF1LE_1LG0LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_492_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LG_0LE1RF_1LA1LC_1LG1RD_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_492_18 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD---_1RE1RF_1RC1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD---_1LE1LF_1LC1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_492_19 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LC1LA_1LE0RF_0RG1RF_---1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RC1RA_1RE0LF_0LG1LF_---1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_492_20 : ~halts (TM_from_str "1RB1LA_0RC1RG_0LD---_1RE1LD_1LF0RE_0RB0LA_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_492_21 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0RE---_0RF0RG_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_1LD1LC_0LE---_0LF0LG_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_492_22 : ~halts (TM_from_str "1RB1LA_1LC0LB_0RD0LD_1RE0LG_0RE0RF_1LF0LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_492_23 : ~halts (TM_from_str "1RB1LA_1LC0LC_0RE1RD_1RG1RC_1LF1RE_0LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RC_0LE1LD_1LG1LC_1RF1LE_0RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_492_24 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LA0LD_0LE0LG_1RF1LE_0RB0RF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
