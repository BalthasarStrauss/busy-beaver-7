(* BEC7_2113.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2113) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2113_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_0RF0LG_0LB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2113_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2113_02 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_1RB1LE_1LD0LF_1LB1RG_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2113_03 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RG1RF_1LB1RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LG1LF_1RB1LC_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_2113_04 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RG1RF_1RB1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LG1LF_1LB1LC_0LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2113_05 : ~halts (TM_from_str "1RB1LD_1RC1RD_0LA0RC_---1LE_0LF1LF_1LB0LG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2113_06 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_1RA0LF_1LA0LE_0LG1RE_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2113_07 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LD1LC_0LE0LG_1LA0RB_1RA1RA_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [1] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2113_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_0RD0RB_1LD0LE_0LA1LE_0RG0LE_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2113_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LC0LD_0LE1LA_1RF1LD_0RB0RG_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_2113_10 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RA1LD_0LB---_1RF0LE_0RF0RA_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2113_11 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LE0LD_0LC1LB_0RF---_1LF1RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RE0RD_0RC1RB_0LF---_1RF1LG_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2113_12 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RF0LD_0LE1LF_1LA0RC_0RG1RA_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2113_13 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LA1LD_0LE0RF_0RB0LG_1RC1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_1RA1RD_0RE0LF_0LB0RG_1LC1LB_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2113_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1LF_---1RE_0LA0LC_0LE1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2113_15 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RC_0LE0RB_0LA0LF_1LG0LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2113_16 : ~halts (TM_from_str "1RB1LE_1RC1LF_0LD0RC_1RC1LA_1LD0LF_1LB1RG_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_2113_17 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0LA_1LB0RC_---1RB_0LB1LG_0LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_2113_18 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD0LA_1LB0RC_---1LF_0LB0LF_0LB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_2113_19 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD0LA_1LB0RC_---1LF_0LB0LG_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2113_20 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA0LE_1LF1RC_---0LG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2113_21 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD0RE_0RE1RD_1LF1LC_1LG---_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD0LE_0LE1LD_1RF1RC_1RG---_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2113_22 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1RF_1LB0LE_1LB1LA_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2113_23 : ~halts (TM_from_str "1RB1LF_0LC---_1RE1LD_0LC0LB_1RF0RE_0LA1LG_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2113_24 : ~halts (TM_from_str "1RB1LF_0LC0LD_1LE1LA_---1LC_1RF1LE_0LG0RF_0RE1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.
