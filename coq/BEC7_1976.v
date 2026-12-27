(* BEC7_1976.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1976) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1976_00 : ~halts (TM_from_str "1RB1LD_1LC0LA_1RA0LB_0LE1LA_1RF---_1RG0RG_1RB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1976_01 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RA0LB_1RE1LG_0LD0RF_0RE1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1976_02 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LD1LB_1RE0LD_0LF---_1LA1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1976_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1RB_1RE0LD_0LA0RF_0RG---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1LB_1LE0RD_0RA0LF_0LG---_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1976_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LE1RC_1LG0LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1976_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LC_1LF1LG_0RB---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1976_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_---1RF_1LE0RG_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_---1LF_1RE0LG_0LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_1976_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RF_0LG0LE_1LF1LA_1RB0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RD1LF_0RG0RE_1RF1RA_1LB0RA_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B E (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1976_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LA0LF_0RE1LG_0RG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1976_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF1LG_1LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1976_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1RB0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1976_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1RF0RE_0LF1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1976_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LC0LE_1LF0LG_1LA1RB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1976_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RF0LE_0LD0LG_1LB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1976_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_1RB1LE_0RB0LF_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1976_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD0RC_1RE0LG_1LA0LF_---1RD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1976_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RD_0RE1RD_1RF---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LD_0LE1LD_1LF---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1976_17 : ~halts (TM_from_str "1RB1LE_0LC0LE_1LF1LD_0RA0RD_0LB0RG_1LG---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1976_18 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RD_1LE0RF_1RA0LE_0RD1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LD_1RE0LF_1LA0RE_0LD1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1976_19 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RD0LC_1LE1RD_1LF0RB_1LC1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LD0RC_1RE1LD_1RF0LB_1RC1RG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1976_20 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RA_0LE0LA_1RF0LD_0RF1RG_1LA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1976_21 : ~halts (TM_from_str "1RB1LE_1RC0LF_0LD0RE_1RA1LD_0RC0LD_1LB1LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1976_22 : ~halts (TM_from_str "1RB1LE_1RC0LF_0LD0RG_1LF0LA_0LC---_1LB0RE_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1976_23 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RB_1LA0LF_1LD0LD_0LG0LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1976_24 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RG_0LD1LE_---0LF_1RF1RA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LG_0RD1RE_---0RF_1LF1LA_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
