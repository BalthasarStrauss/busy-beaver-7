(* BEC7_921.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 921) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_921_00 : ~halts (TM_from_str "1RB1LC_0LC1RD_---1LA_1LE0RE_0RF1RE_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_---1RA_1RE0LE_0LF1LE_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_921_01 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD1RC_1RB1RF_1LA---_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD1LC_1LB1LF_1RA---_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_921_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LG_1LE---_1RF0LE_0RF0RA_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_921_03 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LD_1LE1LD_1RF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_921_04 : ~halts (TM_from_str "1RB1LC_1RC1LD_1LA0LC_1LE0RD_1RF0RE_1RG1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RD_1RA0RC_1RE0LD_1LF0LE_1LG1LE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C A [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_921_05 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RF0LD_0RE0LE_1LA---_0LB1RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat B G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_921_06 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RG_1LE0RC_0LA0LF_0LE1RE_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1LD1LG_1RE0LC_0RA0RF_0RE1LE_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_921_07 : ~halts (TM_from_str "1RB1LD_1RC0LD_0LD0RG_1LB1LE_0RA1LF_0LB---_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_921_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LC_0LF1RG_0RA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_921_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1RC_0LA1LE_0LG1RF_1RB1LF_0RC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_921_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RG_1RC1RE_---1LF_1LA0LF_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD1LG_1LC1LE_---1RF_1RA0RF_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_921_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1LF0LG_1LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_921_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_1LE1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_921_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LC0LE_1LF0LG_1LB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_921_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_0RF0LG_0LB1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_921_15 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_0LG0LE_1LB0LF_0RB1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_921_16 : ~halts (TM_from_str "1RB1LE_0LB1RC_0LD1RC_1RF1RE_1LA0RD_1LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1LC_0RD1LC_1LF1LE_1RA0LD_1RG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_921_17 : ~halts (TM_from_str "1RB1LE_0LC0LB_1RD1LB_1RE0RD_0LA1LF_---1LG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_921_18 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RE1LD_0LC0LF_1RB1LE_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_921_19 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1LC_0LA0RD_1LF---_1LC0LG_0LB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_921_20 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD0RF_1LD0LE_1LA0LG_0LG0RA_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B C [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=10 *)
Lemma bec7_921_21 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RF_0LA---_1LA0LG_0RD0RC_1RG0RC") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_921_22 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RG_1LE1RD_0LF0LE_0RA1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD1LG_1RE1LD_0RF0RE_0LA1RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_921_23 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LD1RC_1RG1RE_1LF0RE_0LF1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RD1LC_1LG1LE_1RF0LE_0RF1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_921_24 : ~halts (TM_from_str "1RB1LE_1LC1LG_1LD0LB_0LE0RG_1RF0LE_0RF0RA_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
