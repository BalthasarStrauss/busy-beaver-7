(* BEC7_1524.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1524) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1524_00 : ~halts (TM_from_str "1RB1LC_1LC1LE_1LA1LD_0LB0LD_0LG1RF_0RE0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F E [1;0] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1524_01 : ~halts (TM_from_str "1RB1LC_1LC1RB_---1LD_1LA0RE_1LG1RF_1RE1RD_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_---1RD_1RA0LE_1RG1LF_1LE1LD_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1524_02 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_1LD0LE_1RF0RE_1RG1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LD_1RA0RC_1RD0RE_1LF0LE_1LG1LE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C A [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1524_03 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD0RF_1LB0RG_0LB---_1RA1RF_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD0LF_1RB0LG_0RB---_1LA1LF_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1524_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---1RF_0LC1LG_---0RE") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1524_05 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_1LG---_0RG1LB") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1524_06 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD0RF_1LE1RD_0LA0LE_1LA0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD0LF_1RE1LD_0RA0RE_1RA0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1524_07 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RE_0LG1LC_0RC0LF_1LB0LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1524_08 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_1LE0RA_1LA---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1524_09 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LF1LE_0LB---_1LB0LG_0LA0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1524_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0RG0RF_0RG---_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0LG0LF_0LG---_1RC0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1524_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RG_1LG0LE_1LD0LF_0LD---_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1524_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_0RF0LG_0LG1LA_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1524_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LF0LG_1LA---_0RB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1524_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LF0LG_1RB0RA_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1524_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_1LA0LF_---1LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1524_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_1LF1LG_0RA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1524_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LA0LF_---1LE_0RC0RA") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1524_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LA0LF_---1LE_1RB0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1524_19 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_---0LE_1LF0LB_1LG0LB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1524_20 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_1RC0LE_1RC1RF_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1524_21 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_1RG1RF_1LB0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_1LG1LF_1RB0LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1524_22 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LF_1RE0LD_1RC1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1RF_1LE0RD_1LC1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1524_23 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LB1LD_0LE---_1RF0LE_0RF1LA_1LE0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1524_24 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RA_1LB1RD_1RF1RG_---0RG_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LA_1RB1LD_1LF1LG_---0LG_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
