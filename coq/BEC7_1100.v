(* BEC7_1100.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1100) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1100_00 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RD1RC_1RE1RD_1LA0RD_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_1LD1LC_1LE1LD_1RA0LD_0RA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1100_01 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RG_1LE0RD_0LE0LF_1RA0RC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LG_1RE0LD_0RE0RF_1LA0LC_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1100_02 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD1RE_0LE0RD_0LA1LB_1RG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1100_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LE1LD_0LE1LB_0RF---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1100_04 : ~halts (TM_from_str "1RB0LF_1LC1LD_1RD1LC_0LE0RD_1RC1LA_1LB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1100_05 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RE1RD_---0RB_0RF1RE_1LG0LA_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0LE1LD_---0LB_0LF1LE_1RG0RA_1RA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1100_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_1RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_1LF1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1100_07 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RC0RD_1LE1RD_---1LA_1LG1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1100_08 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RG_1LE1RD_0LA0LE_1RA1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LG_1RE1LD_0RA0RE_1LA1RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E A [0] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1100_09 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RA_1LE1LA_1LC---_1LA1LD_0RB1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1100_10 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RE1LE_0LG0RA_1LA---_0RB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1100_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LB_1LG0LB_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1100_12 : ~halts (TM_from_str "1RB0LF_1RC1LF_0LD0RC_1RA0LE_---1LA_1LB0LG_0RD0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1100_13 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LC0RD_1LA0RE_1RD1RE_0LA1LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1RC0LD_1RA0LE_1LD1LE_0RA1RF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1100_14 : ~halts (TM_from_str "1RB0LG_0LC0LG_1LD1LB_0LE0LB_1LF---_0RA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1100_15 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LE1RD_0RB1LF_1LG1LD_0LG---_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1100_16 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LD1LC_1LE1RE_1LA0LC_1LE0RB_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1100_17 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE0LD_1LB0RA_1LA---_0RB1RA_1LA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1100_18 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_0RE0RD_0LF1RB_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1100_19 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD0RA_1RE1RD_1LB0RD_0LB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD0LA_1LE1LD_1RB0LD_0RB1RG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1100_20 : ~halts (TM_from_str "1RB0LG_0RC1RD_0LD---_1RE1RA_1RF0RC_1LA0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_0RD---_1LE1LA_1LF0LC_1RA0LE_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1100_21 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LD0LE_1RF1LE_1RB0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1100_22 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LB_---1LE_1RF0LE_0RF0RB_0LD1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1100_23 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1LE1LB_0RF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1100_24 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RE0LD_1LB0LD_---0RF_1LG1RC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LE0RD_1RB0RD_---0LF_1RG1LC_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
