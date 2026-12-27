(* BEC7_1076.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1076) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1076_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_0LG---_1RG1LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=001 *)
Lemma bec7_1076_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LE_1LE---_0LF0RA_1LG0LC_1LA0RF") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1076_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1LE1LD_0LF0RD_1LA0LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1076_03 : ~halts (TM_from_str "1RB1LG_0LC---_0LD1LC_1RE1LA_1RF0LF_1LC0RF_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1076_04 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LB0LE_1RA0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1076_05 : ~halts (TM_from_str "1RB1LG_0LC0RE_1RA1LD_1LB1LF_---0RB_0LA0LG_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1076_06 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LA1LC_0LE0RD_0RF0LA_1RB0LE_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1076_07 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RB_0LE0RG_1RD0LF_1LE1LF_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1076_08 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD0LD_1LE0RC_0LF1LF_0LG---_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1076_09 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD---_1LE0RD_0LE1LF_1RG1RD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD---_1RE0LD_0RE1RF_1LG1LD_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1076_10 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0RB_1LE1LD_1LA0LF_1RC1LE_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1076_11 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0LC_1RE0LC_1LA0RF_0RE1RC_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1076_12 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD1LC_1RE0RD_0LE1LF_0LG1RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1076_13 : ~halts (TM_from_str "1RB1LG_1LC---_0LC0LD_1RE1LD_1LF0RF_1RA1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RC0RD_1LE1RD_1RF0LF_1LA1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1076_14 : ~halts (TM_from_str "1RB1LG_1LC0LA_0LG1LD_1RE1LD_0RF0RE_0LB1RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1076_15 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LD1LD_1LA0LG_1RF1LE_0RB0RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1076_16 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RD1LC_0LE0RD_1RD1LF_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1076_17 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LG1RD_1RE1LD_0RF0RE_0LB1RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1076_18 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_1RE0RD_0LB0LF_0LG1RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1076_19 : ~halts (TM_from_str "1RB1LG_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0LB---_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1076_20 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RG0LC_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LG0RC_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1076_21 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1076_22 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RB_0RE1RC_1LF1RE_0LG0LF_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LB_0LE1LC_1RF1LE_0RG0RF_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1076_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RC_1LE0RC_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1076_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LF_0RE0RB_1LB0LC_---0LA_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
