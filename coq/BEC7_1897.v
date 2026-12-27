(* BEC7_1897.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1897) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1897_00 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LG0RD_1RC1RE_1LF---_0LG1RA_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RG0LD_1LC1LE_1RF---_0RG1LA_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1897_01 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LA0LG_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1897_02 : ~halts (TM_from_str "1RB0LC_1LC1LE_1RE1LD_1LC1RA_1RA0RF_---1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_1LE1RD_1RC1LA_1LA0LF_---1LG_1LE0LG")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;1;0;0] [0;1;0;0] [1;1;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1897_03 : ~halts (TM_from_str "1RB0LC_1LC1RA_---1LD_1RD1RE_0RA1RF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_---1RD_1LD1LE_0LA1LF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1897_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_---1LD_1LA1RF_0RB1RA_0LC1RG_1LC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1897_05 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LB_0LG0LE_1RF1LE_0RB0RF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1897_06 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_1LE1LG_1RF1LE_1RB0RF_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1897_07 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LA1RC_0LE1LD_1LF---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1897_08 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA1LF_1LF0LE_1LD---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1897_09 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RD_0RC1LE_1LA0LG_1LB0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1897_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RC_0RE1LD_1LE0LF_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1897_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1RC_1LA0LD_1RF0LE_1RB0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1LC_1RA0RD_1LF0RE_1LB0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1897_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD---_1LA1LE_1LA1LF_1LD1RD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1897_13 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_0LA1LC_1RF1RE_---1RB_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LG_0RA1RC_1LF1LE_---1LB_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1897_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_1RC1RF_1LF1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_1LC1LF_1RF1LE_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1897_15 : ~halts (TM_from_str "1RB0LE_0LB1LC_0LD1LC_1RE1LG_1RF0LF_1LC0RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1897_16 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1RF_1LA0RG_0LA1LD_1RG---_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD1LF_1RA0LG_0RA1RD_1LG---_1LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1897_17 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_0LG1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1897_18 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LD0LF_1LG1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1897_19 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_0RC1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1897_20 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RE1LD_1LC0LG_1RA1LF_1LB1RB_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1897_21 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB0RA_1LA1LG_0RB1RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1897_22 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB1LG_1LA1LE_0RB1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1897_23 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RE1LD_1RA1LA_1RG0LF_1LB---_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1897_24 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LG_0LB0RD_1LC0LF_1LE---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
