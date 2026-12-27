(* BEC7_1919.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1919) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=11 *)
Lemma bec7_1919_00 : ~halts (TM_from_str "1RB0LB_0RC0LF_0RD1RE_1LE1RG_1LF0RC_0LB---_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RF_0LD1LE_1RE1LG_1RF0LC_0RB---_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F B [0] [0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1919_01 : ~halts (TM_from_str "1RB0LB_1LC---_1LE1LD_0RA1RG_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1919_02 : ~halts (TM_from_str "1RB0LB_1LC0LB_1RF0RD_0RC0LE_1LA---_1RG1RD_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RB_1LF0LD_0LC0RE_1RA---_1LG1LD_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1919_03 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LA_1RE1LD_0LA0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1919_04 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RA_1LE1RD_1LF0LE_1RC0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LA_1RE1LD_1RF0RE_1LC0RE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1919_05 : ~halts (TM_from_str "1RB0LB_1RC1RF_0RD1RE_1LB1RD_1LA---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LF_0LD1LE_1RB1LD_1RA---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1919_06 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1RA_1RE0RB_1LF1RD_0RB0LG_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD1LA_1LE0LB_1RF1LD_0LB0RG_1LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1919_07 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1LE_1RA---_1RF0RF_1LA1LF_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1919_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LC_1LB---_1RB0RF_0RC0RG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RC_1RB---_1LB0LF_0LC0LG_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1919_09 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LA_1RE0RB_1RF1RC_1LA1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD0RA_1LE0LB_1LF1LC_1RA1LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1919_10 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LE1LD_1LE1LG_1LA1LE_1LA0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1919_11 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LA1LD_1LA0RG_0LC1RF_1RB---_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_0RA1RD_1RA0LG_0RC1LF_1LB---_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1919_12 : ~halts (TM_from_str "1RB0LD_0LC1LA_1LF1RD_1RE0LG_1RF1LE_0RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1919_13 : ~halts (TM_from_str "1RB0LD_0LC1LE_0RF0LD_1LA---_1RF1LE_0LG0RF_0RE1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1919_14 : ~halts (TM_from_str "1RB0LD_0LC1LE_1LB0LD_1LA---_1RF0LE_0RF0RG_0RB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1919_15 : ~halts (TM_from_str "1RB0LD_0LC1RF_1RD1RC_0LE0RB_1LA1LE_0LG0RF_1RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E F D [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1919_16 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1LD_1LA1LD_0RB1RE_0RE1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1919_17 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1RD_1LA1LD_0RB1RE_0RE1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1919_18 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LD0LC_0RE0LB_0RF---_1RG0LA_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_0RD0RC_0LE0RB_0LF---_1LG0RA_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1919_19 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1RA_1LE0RD_0LE0LF_0LG1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD1LA_1RE0LD_0RE0RF_0RG1RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1919_20 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1RA_1LE0RD_0LE0LF_1LG1LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD1LA_1RE0LD_0RE0RF_1RG1RB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1919_21 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RE_0LA1LD_1LA0RF_1RE1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LE_0RA1RD_1RA0LF_1LE1LF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1919_22 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_0LA1RE_1LE1LC_1RC1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LF_0RA1LE_1RE1RC_1LC1LG_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1919_23 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_1RG---_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_1LG---_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1919_24 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_1RC1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
