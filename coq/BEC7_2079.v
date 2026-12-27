(* BEC7_2079.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2079) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2079_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RA1LC_1LA0LE_1RC1LA_0RB1RG_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2079_01 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LC_1LE1LA_1LF---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2079_02 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_0LF1LE_1RF0LG_1LA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2079_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1RA_1LE0RD_0LE0LF_1LG1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD1LA_1RE0LD_0RE0RF_1RG1RB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2079_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD1LG_1LA1LE_---0LC_0LA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2079_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0LG_1LA0LE_0RC0LD_0RB1RA_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2079_06 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1LD_0LE---_1LF1LC_1LG0LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2079_07 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_1LE1LB_1LA1LG_0RB1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2079_08 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LB_0RB0RD_0LF0LG_---0LG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_2079_09 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_1LF0LF_1RA0RG_1LC---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2079_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LB_1LA1RC_1LD0LA_0RG1RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RB_1RA1LC_1RD0RA_0LG1LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2079_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LE0RE_1RB0LA_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RE0LE_1LB0RA_---1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2079_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LA0LG_1LF0LE_1LC0RG_0RF1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_2079_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1LE0LE_1LA0RC_0RG1RA_---0RF") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2079_14 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LD0LC_1RA1RF_1RB0RF_1RG0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RD0RC_1LA1LF_1LB0LF_1LG0RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2079_15 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LB_0RD0RB_1LF1LG_---1RA_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2079_16 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA0RD_1RC1RD_0LG1LC_1LE1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA0LD_1LC1LD_0RG1RC_1RE1LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2079_17 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1RC_1LA0RC_0LF1LD_0LE0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1LC_1RA0LC_0RF1RD_0RE0LE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_2079_18 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD1RB_1LA0RC_0LA0LF_0LG1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD1LB_1RA0LC_0RA0RF_0RG1RD_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E F [1] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2079_19 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_1LE1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2079_20 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF0LF_1LA0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2079_21 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LB0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2079_22 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_1RD0LE_1LF0RB_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2079_23 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1LF0LF_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2079_24 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RE_1LA0RC_0LB1LD_0LA1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LE_1RA0LC_0RB1RD_0RA1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
