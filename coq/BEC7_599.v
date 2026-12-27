(* BEC7_599.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 599) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_599_00 : ~halts (TM_from_str "1RB0LC_0LA1LA_1LD0LG_1RE1LD_1RF0RE_0LB0RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_599_01 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1LD_1RE1LD_0LF0RE_0RD1LG_0LA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_599_02 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1RA_1LB0RF_0LB0RF_1RD1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1LA_1RB0LF_0RB0LF_1LD1LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_599_03 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LG_1RE0RD_0LF1LE_1RC0LC_0RA1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_599_04 : ~halts (TM_from_str "1RB0LC_1LA0LD_1RD1LC_0RD0RE_1LB1LF_0LG---_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_599_05 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0RC_1LB1LG_1RD0LF_0LE---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_599_06 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF1LD_1RB0LG_0RB1LD_0LA---_1LD0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_599_07 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1RC_1LE1LD_0LF---_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_599_08 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_---1LE_1LF0LE_1RG0LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_599_09 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RG_0LB1RE_1LF0LF_1RG1LE_0LA0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_599_10 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RE_0LA1LD_0LG0RF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LE_0RA1RD_0RG0LF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_599_11 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RD_0RC1LE_1LA0RC_1LB1LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_599_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_1LF1LC_1RC1RF_1RB1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_1RF1RC_1LC1LF_1LB1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_599_13 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LD0RC_1RE0LF_---1RC_0LG1LA_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_599_14 : ~halts (TM_from_str "1RB0LE_0LC1RD_---1RD_1LA0RD_0LF1LG_1LA1LF_1RF0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_599_15 : ~halts (TM_from_str "1RB0LE_1LC---_0LD0LC_1RE0RG_0RF0RA_1LD1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0RD0RC_1LE0LG_0LF0LA_1RD1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_599_16 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD0RF_1LB0LE_1LG0LD_0RC0RA_1LB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_599_17 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RF1LE_1LA0LC_0RG---_1RC1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_599_18 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1RC_1LA0RC_0LA1LD_---1RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD1LC_1RA0LC_0RA1RD_---1LG_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_599_19 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RB_0LE0LD_1RE0RB_1LA1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1LB_0RE0RD_1LE0LB_1RA1LG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_599_20 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RC_1LE0RC_1RB0LF_1LG1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LC_1RE0LC_1LB0RF_1RG1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_599_21 : ~halts (TM_from_str "1RB0LF_0LC0LE_1RD1LB_0RD1RA_0LA1LG_1RD0LF_---0LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_599_22 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RF1LD_1LE0RC_1LC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_599_23 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RE1LD_1LC1LA_1RG1LF_---0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_599_24 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE0LD_0LC1RB_1RF1RD_1RA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE0RD_0RC1LB_1LF1LD_1LA0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
