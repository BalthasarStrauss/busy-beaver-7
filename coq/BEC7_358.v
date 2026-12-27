(* BEC7_358.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 358) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_358_00 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RC_1RB1LA_1LB1RF_1LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_358_01 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RC_---1RA_1RD1RF_1LG0RF_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD1LC_---1LA_1LD1LF_1RG0LF_0RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_358_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD1RA_1LE1LD_1LA1LG_0RB1LB_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_358_03 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1RC0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_358_04 : ~halts (TM_from_str "1RB0LE_1RC1LG_1RD0LA_1LA0RC_0LA1LF_---1LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RG_1LD0RA_1RA0LC_0RA1RF_---1RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_358_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RC_1LA0RC_0LF1LD_0LE0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LC_1RA0LC_0RF1RD_0RE0LE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_358_06 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RE1RD_1RE1RG_1LA0RC_0LA1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1LE1LD_1LE1LG_1RA0LC_0RA1RE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_358_07 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1RE1LB_1RB---_1LA1LF_0RB1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_358_08 : ~halts (TM_from_str "1RB0LF_1LC---_0RE0RD_0RC1RC_1RF1RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0LE0LD_0LC1LC_1LF1LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_358_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1LE_1RA0RA_0LE0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_358_10 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LF0RD_1RE1LD_0RB0RE_1LG---_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_358_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RG_1LA1LE_0LE0RF_1LD1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LG_1RA1RE_0RE0LF_1RD1RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_358_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RA1LE_1RA1LE_---0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_358_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF0RE_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_358_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LG_1RF0LB_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_358_15 : ~halts (TM_from_str "1RB0LG_0RC1LC_0LD1LC_1RE1LE_1RF1LA_1LC0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_358_16 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_0RE1LF_0LF---_1RA0RA_0LF0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_358_17 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_0RF0RE_1RF0RC_1RB1RF_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_0LF0LE_1LF0LC_1LB1LF_1RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_358_18 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LC_1LE---_1RF1LE_0RG0RF_0RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_358_19 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD0LC_0RE1RG_0RF1RD_1LA1RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1RD0RC_0LE1LG_0LF1LD_1RA1LE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_358_20 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0RE1LC_1LF0RD_1RC---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_358_21 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1LG_1RE1LD_0LF0RE_1RD1LA_1LF0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_358_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA1LF_1LE---_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_358_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RF0LE_1LD1LF_1RC1RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_358_24 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1LD0LF_0LA0LB_0RA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
