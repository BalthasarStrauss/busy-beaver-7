(* BEC7_021.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 21) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_021_00 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RD0RD_1RE1LD_0LA0RE_0LB1LC_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_021_01 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LD1LC_1LE1RE_0RA0LC_1LA---_1LF0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_021_02 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_0LG1RF_0RG0RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_0RG1LF_0LG0LD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_021_03 : ~halts (TM_from_str "1RB1LF_1RC1LB_1RD1RA_0LD1RE_0LB---_1LD0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RB_1LD1LA_0RD1LE_0RB---_1RD0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_021_04 : ~halts (TM_from_str "1RB1LG_0LC1LA_1RD1LC_1LB1LE_1RF0LE_0RF0RD_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_021_05 : ~halts (TM_from_str "1RB1LG_0RC0RB_0RD1RD_1LD1LE_0LF0LA_1RC1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_021_06 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RB_1LE1RA_---0LF_1RC0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_021_07 : ~halts (TM_from_str "1RB1LG_1LC---_1RF0RD_1LE1RD_0LC0LE_0RG1RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1LF0LD_1RE1LD_0RC0RE_0LG1LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_021_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LF1LD_1RE1LD_0RB0RE_0LG0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_021_09 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LG1LD_1RE1LD_0RF0RE_0LB1LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_021_10 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RF_1LA1LD_1LB1LE_0RC1RB_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_021_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RB_0RE0LE_1RD1RF_1LG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_021_12 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LE1LD_0LB0LC_1RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_021_13 : ~halts (TM_from_str "1RB1RB_0RC---_1LD1RC_1RE1LG_1LF0RE_0LF1LG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC---_1RD1LC_1LE1RG_1RF0LE_0RF1RG_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_021_14 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD0RG_0LD1LA_1LF1RE_0RD0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LE_1RD0LG_0RD1RA_1RF1LE_0LD0RD_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_021_15 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_1RE0RE_1RF1RE_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_1LE0LE_1LF1LE_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_021_16 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RA1LD_1RE0LB_---1LF_1LD1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RD_0LA1RD_1LE0RB_---1RF_1RD1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_021_17 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA1LB_---0LE_0LF0RE_1RA1LF_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_021_18 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LA0RB_0RC1RE_1LF1RG_0LD0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_1RA0LB_0LC1LE_1RF1LG_0RD0RF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_021_19 : ~halts (TM_from_str "1RB1RD_1RC1LA_1RD1RF_1LE0RD_0LE0LA_---0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RA_1LD1LF_1RE0LD_0RE0RA_---0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_021_20 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LD1LB_1RE0LD_0RE1RF_1LC1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_021_21 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RB_1RE0LE_0LD1LC_0RA1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD0LB_1LE0RE_0RD1RC_0LA1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_021_22 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RC_0RB0LA_1LF0LG_1LA0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_021_23 : ~halts (TM_from_str "1RB1RF_0LC1RE_1LD1RC_0RB0LD_0RF0RA_1RC1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LE_1RD1LC_0LB0RD_0LF0LA_1LC1LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_021_24 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LB0RG_0LB0LB_1RC---_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RB0LG_0RB0RB_1LC---_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
