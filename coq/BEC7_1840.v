(* BEC7_1840.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1840) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1840_00 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LD0RB_1RA0LE_0LG1LC_1RC1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LF_1RD0LB_1LA0RE_0RG1RC_1LC1LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_1840_01 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LG_1LA1LA_1RF0RE_0LA1LB_0LC---") c0.
Proof. solve_bec7_vm 1000%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1840_02 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LE_1RA---_0LF0LC_1LA1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1840_03 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LA0RD_0LE---_1RF1LE_1RG0RF_0LG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1840_04 : ~halts (TM_from_str "1RB1LC_0RC1RD_0LC1LA_1LE0RE_0RF1RE_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LD_0RC1RA_1RE0LE_0LF1LE_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1840_05 : ~halts (TM_from_str "1RB1LC_1LA0LD_1RA0LC_1RE0RD_1RF1RD_0LA1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1LA0RC_1LE0LD_1LF1LD_0RA1LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E C C [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1840_06 : ~halts (TM_from_str "1RB1LC_1LA0LE_0LD1LG_0RB1LD_1RF1LE_1RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1840_07 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LC_0RF1RE_1RF0RG_1RB1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RC_0LF1LE_1LF0LG_1LB1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1840_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_1RF1RE_---0RD_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_1LF1LE_---0LD_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1840_09 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LA0LD_0RE0LC_1RE0RF_1RA0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1RA0RD_0LE0RC_1LE0LF_1LA0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1840_10 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LA_1RA1LE_---1LF_1RC0LG_1LF0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1840_11 : ~halts (TM_from_str "1RB1LC_1RC1RB_1RD1LC_1LE0RG_0LE1LF_---1LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1LD1RC_1RE0LG_0RE1RF_---1RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1840_12 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_0LG0RF_0RE1LB_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1840_13 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_0LG0RF_1RF1LB") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1840_14 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---1RF_0LD1LG_0LF0RG") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_1840_15 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LG0RF_---0RE_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1840_16 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LA1RC_---1RE_1LF0RE_0LF1LG_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RD_1RA1LC_---1LE_1RF0LE_0RF1RG_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1840_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RC_0LF1RE_1RB1LE_0LG---_0RC1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1840_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LF_0LA1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1840_19 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LF_0LA1LE_0LG1RF_1RB1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=11 *)
Lemma bec7_1840_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RF0RE_0RG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LF0LE_0LG0LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1840_21 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RG_1LB1LA_---0LF_1LA0RG_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1840_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_0LF1LG_0RG1LC_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1840_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_0LF1LG_1RG1LC_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1840_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LC0LE_1LF0LG_1LA1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
