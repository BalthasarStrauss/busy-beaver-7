(* BEC7_607.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 607) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_607_00 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LD0LC_1LE0RE_1RF1RB_---0RG_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_1RD0RC_1RE0LE_1LF1LB_---0LG_1RD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_607_01 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RC_0LE0RA_1LB1RF_1LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_607_02 : ~halts (TM_from_str "1RB1LD_1RC---_0LD1RE_0LA1LC_0LD0LF_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_607_03 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RB_1LG1LE_0LF1LE_0RC0RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_607_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LA0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_607_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_1LA0LF_---1LE_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_607_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_0LF1LG_1RD1LC_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_607_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RE0LE_1RB0LF_1LG1LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_607_08 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LG0LE_1RF0LB_1RC1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_607_09 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_---0LE_0LF1RG_0RF1LA_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_607_10 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD0RC_0LE0LA_1LF---_1LA1LA_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_607_11 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_---0RF_1LB0RG_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_---0LF_1RB0LG_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_607_12 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RD1LB_0LA1RF_1RF1LE_0RD0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_607_13 : ~halts (TM_from_str "1RB1LE_0LC0RB_1LD1LB_0LE---_1RF0LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_607_14 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_0LE0LF_1LA0LE_0LG1RE_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_607_15 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_0LE1LF_1LA0LG_0RG1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_607_16 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RC_1LA0LG_0LF0LG_0RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_607_17 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LF_0LE1LG_1RC1LE_1RB1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_607_18 : ~halts (TM_from_str "1RB1LE_0RC0RF_0RD0RB_1LD0LE_0LA1LE_1LG1LC_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_607_19 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0LD_0LC1LB_0RF1RE_---0RG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LA0RD_0RC1RB_0LF1LE_---0LG_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_607_20 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0LD_0LC1LB_0RF1RE_---1RG_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LA0RD_0RC1RB_0LF1LE_---1LG_1LB1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_607_21 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LA_1LC0LF_1RD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_607_22 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RF1LD_1LE1RD_1LA0LC_---0RG_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_607_23 : ~halts (TM_from_str "1RB1LE_1LC0RE_---1LD_1RB0LD_0RG1RF_1LA0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LE_---1RD_1LB0RD_0LG1LF_1RA0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_607_24 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RD0LB_1RA1LD_1RF0LE_0RF0RA_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
