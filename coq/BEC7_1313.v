(* BEC7_1313.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1313) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1313_00 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RC_1RF1LA_1LB1RG_1RC1LG_1LF0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1313_01 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RF_1LD1LE_0LG0LA_0RC0RA_1RF1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1313_02 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LC_0LA1LF_1LC1LA_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1313_03 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD0RC_1RF1LA_1LD0LG_1RC1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1313_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RG_1LE---_1LA0LC_0RB1RA_1LG1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1313_05 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_1LF0LG_0RE0RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1313_06 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_0LF0LF_1LA1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1313_07 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LC0LF_---1LG_0RD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1313_08 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1LE0LA_0LF0LG_1LA1LA_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1313_09 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0LF_0LB1LA_1RA---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1313_10 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD1LF_1LA1RE_---1LB_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1313_11 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LD1LB_1LE---_1RF0LA_1LA0RF_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1313_12 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1RA1LE_0LB---_1LA0LC_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1313_13 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1RA1LE_0LC---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1313_14 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1RA1LE_0LC---_1LA0RE_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1313_15 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RD_1LC0RE_0RF1RE_1LG0LA_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD1LD_1RC0LE_0LF1LE_1RG0RA_1RA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1313_16 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RB_1LE1RC_0LA0LE_0RB0LG_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LB_1RE1LC_0RA0RE_0LB0RG_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1313_17 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD1RA_1RE0RC_1LF---_1LA1LG_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1313_18 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0LB_0RE0RD_1RC1RG_0LA1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0RB_0LE0LD_1LC1LG_0RA1LC_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1313_19 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RB0RG_1LF0LA_1LA1LE_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1313_20 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LA_0RB1LA_1LF0LG_1LA0RE_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1313_21 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RE1LA_0LC0RD_1RD1LE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1313_22 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD1LG_1RE0RC_0LA1LB_1LB1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1313_23 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RA_0LE1LD_0RB1LB_1LA1LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1313_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF0LE_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
