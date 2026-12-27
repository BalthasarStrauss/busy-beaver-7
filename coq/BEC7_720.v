(* BEC7_720.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 720) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_720_00 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD0RC_1LD1RE_0LG1LF_0LA1LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_720_01 : ~halts (TM_from_str "1RB0LC_1LA1RB_0LD1LC_1LE1LF_1RF0LE_0RF0RG_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_720_02 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RF0LD_1LE1RC_1LC1RA_0RA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LF0RD_1RE1LC_1RC1LA_0LA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_720_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_1LA0RG_1RG1RF_---0RA_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_1RA0LG_1LG1LF_---0LA_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_720_04 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0LE_0RE0LD_1RF1RA_1LA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0RE_0LE0RD_1LF1LA_1RA1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_720_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD1RE_0RE---_1LB0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LF_0LD1LE_0LE---_1RB0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_720_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1RD_1LA1LD_0RB1RE_1LG0LA_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_720_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1RA_1LE0RD_0LE0LF_1LG1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD1LA_1RE0LD_0RE0RF_1RG1RB_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_720_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0LF_1LA1LB_---0LB_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_720_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD1LF_1LA1LE_---0LF_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_720_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1LF1RF_1RB0RG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1RF1LF_1LB0LG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_720_11 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LD1LB_1LE1LG_1LA0RC_0RB0RE_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_720_12 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_0RC1LG_1LA1LD_0RB1RA_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_720_13 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB1LB_1LA1LG_0RB1RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_720_14 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LD1RD_1LA1LD_1LF1LD_0LB---_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_720_15 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RE0LD_1RC---_0LF0RB_1LA1LF_0LD0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=00 d1=01 *)
Lemma bec7_720_16 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_1LA0RG_0LB0RB_0RD---_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD1LF_1RA0LG_0RB0LB_0LD---_1LD1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E A [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_720_17 : ~halts (TM_from_str "1RB0LE_0RC0LF_0RD0RE_1LB1RE_1RD1RB_1LG0LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_0LD0LE_1RB1LE_1LD1LB_1RG0RB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E F B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_720_18 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RF_1RC1LB_1LC0LG_1RD0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LF_1LC1RB_1RC0RG_1LD0LD_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_720_19 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD---_0LE1LG_1RC1LA_0RF0LA_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_720_20 : ~halts (TM_from_str "1RB0LE_0RC1RC_0LD1LC_1RE1LG_1RF0LF_1LC0RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_720_21 : ~halts (TM_from_str "1RB0LE_1LB1RC_---1RD_1LE0RF_0LA1LE_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1LC_---1LD_1RE0LF_0RA1RE_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_720_22 : ~halts (TM_from_str "1RB0LE_1LC1RA_---0LD_1LE0LD_1RF0RA_0RG0RE_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_---0RD_1RE0RD_1LF0LA_0LG0LE_1RB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_720_23 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_0RA---_0LF1LA_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_720_24 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA0RC_0LA1LD_---1LG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1LC_1RA0LC_0RA1RD_---1RG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
