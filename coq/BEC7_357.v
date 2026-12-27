(* BEC7_357.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 357) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_357_00 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE1LD_0LF0RE_1RD1LA_1LF1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_357_01 : ~halts (TM_from_str "1RB0LC_0RC1LE_1RD1LG_0LB0RD_1LF---_1RA0LD_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_357_02 : ~halts (TM_from_str "1RB0LC_1LA1RB_0LD1LF_1RE1LD_0RB0RE_0LG1LC_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_357_03 : ~halts (TM_from_str "1RB0LC_1LA1RB_1RD1LF_1RE0LD_0RE0RB_0LG1LC_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_357_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA0LD_1LE0LF_1RF---_0RB1RG_1LD1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_357_05 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LF_1LE1LA_0RC0LD_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_357_06 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RF_1RE---_1RG1LF_1LE0LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G A [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_357_07 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LD_1LC0LE_1RF0LG_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_357_08 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1LE_1RE1RD_1LF0RG_0LF1LC_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1LD1RE_1LE1LD_1RF0LG_0RF1RC_0LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_357_09 : ~halts (TM_from_str "1RB0LD_1LC0LG_0RC1RA_0LF1LE_0LD0LB_1RC0LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_357_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA1LB_1LE0RA_1LA1LE_---1RG_1RB0RA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E F (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_357_11 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LA0RF_0LE1LE_1LB---_0RC1LC_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_357_12 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LA0RC_1LE1RD_0RB1LF_0LB---_1LB0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_357_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF1LC_1RC1RF_0RG0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RF1RC_1LC1LF_0LG0RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_357_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LC_0LC1LE_1RC1LG_1LA0RF_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_357_15 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD---_0LA1LE_1LA0RF_1RE1RF_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_0RD---_0RA1RE_1RA0LF_1LE1LF_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_357_16 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1LD_0LE---_1LF1LC_1LG1LC_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_357_17 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_1LC1LB_1LA0LE_0RB1RG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_357_18 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RA0LD_0LC1LB_0RC1RF_1RE1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LA0RD_0RC1RB_0LC1LF_1LE1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_357_19 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RD1RC_1LA0RC_0LF1LD_---0LE_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_1LD1LC_1RA0LC_0RF1RD_---0RE_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_357_20 : ~halts (TM_from_str "1RB0LE_1LC1RA_---1LD_0LE1LC_1LF1LA_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_357_21 : ~halts (TM_from_str "1RB0LE_1LC1RA_---1LD_0LE1LC_1LF1LA_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_357_22 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LC_1LB1RE_1RF0RA_0RG---_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RC_1RB1LE_1LF0LA_0LG---_1RF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_357_23 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LD0LC_1RA0RG_1RF0RE_0RD---_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RD0RC_1LA0LG_1LF0LE_0LD---_1LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_357_24 : ~halts (TM_from_str "1RB0LE_1LC1RD_---0LD_1LA0RD_0LG1LF_1LG0LB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
