(* BEC7_1943.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1943) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1943_00 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RB_1RF0LE_0LA1LC_---1RG_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LB_1LF0RE_0RA1RC_---1LG_1LC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1943_01 : ~halts (TM_from_str "1RB0LF_0LB1LC_1RD1LC_1RE0RD_1LA0LG_1LE---_0LF0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1943_02 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1RA0LG_0RB1RA_1LA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E A [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1943_03 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LF0LD_1LE1LB_0RB1RG_1LA1LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1943_04 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LE0LD_1LB0RA_0RF---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1943_05 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RA0LD_1LE0RA_1LC---_1LA0LF_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1943_06 : ~halts (TM_from_str "1RB0LF_0RC---_1LC1RD_0RE0RE_0RF1RE_1LG0LA_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RC1LD_0LE0LE_0LF1LE_1RG0RA_1RA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1943_07 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1RF_1LE---_0LA0LD_0LG1RF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1943_08 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD1RE_0LE0RD_0LA1LB_1RC---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1943_09 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD0RF_1LE0RD_0LE1LA_1LE1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LA_0LD0LF_1RE0LD_0RE1RA_1RE1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1943_10 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RD0RC_0RB1RE_1LA---_1LE1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1943_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA0LE_1LG0RF_1LE---_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1943_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1LA_1RE1LD_0LC0RE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1943_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RF1LD_1RE1LG_0RB1RA_1LA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1943_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LE1LD_1LE1LB_0RF---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1943_15 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RC_0LA1LE_1LG0LA_0LB0RF_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1943_16 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_0LE0RD_1RC1LA_1LB0LG_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1943_17 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1LD_1LE0RE_---0LA_1LA1LF_0RB1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1943_18 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF0RD_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1943_19 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0LC_0LG1LB_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1943_20 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1RE_1LA0LG_1LE1RE_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1943_21 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LB_1LB0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1943_22 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RC_0RF0LE_---1LF_1LG0LA_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1943_23 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0RG_1LE0RB_---1LA_1LA1LF_0LD0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1943_24 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LB0LF_0RB1LB_1LG---_1LA1RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
