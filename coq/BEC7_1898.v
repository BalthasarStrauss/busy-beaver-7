(* BEC7_1898.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1898) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1898_00 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_1RA0LE_1LG0LF_0RC0RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1898_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1LE1LF_1LA0RC_0RG1RA_---0RF") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1898_02 : ~halts (TM_from_str "1RB0LE_1LC1RD_---1RB_1LA0RD_0LG1LF_1LG0LB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1898_03 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0RC_0LA1LD_1LG0LF_1RB0RB_0LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1898_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0LG_0LD1LE_1LA1LC_0RB1RA_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1898_05 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LB_1LA1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1898_06 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD0LA_1LB0RC_1RD1LF_---0LC_0LB0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1898_07 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RB_0RF0LE_0LA1LC_---1LA_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LB_0LF0RE_0RA1RC_---1RA_1LC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1898_08 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0LE1LA_0RC---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1898_09 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RA_1LE---_0LA1LD_0LG1RF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1898_10 : ~halts (TM_from_str "1RB0LF_0RC0RB_1RD0RG_1LE1RD_0LF0LE_1RA1LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_1LD0LG_1RE1LD_0RF0RE_1LA1RA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1898_11 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD---_1RE1RD_1LF0RG_0LB1LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RG_1LD---_1LE1LD_1RF0LG_0RB1RB_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1898_12 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0LB_0RE0RG_1RC0LB_0LA1RC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0RB_0LE0LG_1LC0RB_0RA1LC_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1898_13 : ~halts (TM_from_str "1RB0LF_1LC0LA_1LD1LC_1RE1LG_0LC1RF_1RE0RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C F E [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1898_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RC1LD_1LE1LB_0RF---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1898_15 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LC_1LE---_0LF1LE_1LA0LC_0RB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1898_16 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LD1LC_1RE0RD_1LA1RD_1LA0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1898_17 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LD0LC_0RD1RE_0RF0LE_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_1RD0RC_0LD1LE_0LF0RE_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1898_18 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LD0LC_1RE0LF_1RA1RF_0RE0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_1RD0RC_1LE0RF_1LA1LF_0LE0LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1898_19 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RE1LA_0LC0RD_1RD1LE_1LB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1898_20 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RC_0LA1LE_1LG0LA_0LB1RC_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1898_21 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD0RG_1RA1LE_---1LC_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1898_22 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1RA0LA_0LG1LA_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1898_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RF1RE_1LA0LG_1RC1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1898_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LE1LA_0RB1LC_0RD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
