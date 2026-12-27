(* BEC7_229.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 229) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_229_00 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LA0LD_0RE0LC_1RE0RF_1RA0RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1RA0RD_0LE0RC_1LE0LF_1LA0LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_229_01 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LD0LC_0RE1RG_0RF1RD_1LA1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1RD0RC_0LE1LG_0LF1LD_1RA1LE_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_229_02 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RE0LD_0LC1LB_1RE0RF_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LE0RD_0RC1RB_1LE0LF_0RF0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_229_03 : ~halts (TM_from_str "1RB1LC_1LC1RD_1RD0LC_0RE0RF_0LB0RB_1LA1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LD_1LD0RC_0LE0LF_0RB0LB_1RA1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_229_04 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LD_0LE1LD_1RF1LE_0RG0RF_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_229_05 : ~halts (TM_from_str "1RB1LC_1RC0LF_0LD0RG_1RA0LE_1LG1LA_1LB0LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_229_06 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LC_1LA0LE_0LF0LG_0RC---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_229_07 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RC1LA_1LG0LE_1RC0LF_0LE1RD_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=00 d1=1 *)
Lemma bec7_229_08 : ~halts (TM_from_str "1RB1LD_1LC1RD_1RG1LA_---1RE_1LF0RE_0LF0RG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LD_1LG1RA_---1LE_1RF0LE_0RF0LG_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_229_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_---1LC_1LB1LF_1RE1LB_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_229_10 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_---1LE_1LA---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_229_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RE_1LA0LA_1RC1LF_0LG0LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_229_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RE_1LA0LA_1RC1LF_1LG0LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_229_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LB0LF_1LG1LE_1LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_229_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1RF0RF_0LF1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_229_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1LF0LG_1LB0LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_229_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_1LA0LF_---1LE_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_229_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1RD0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_229_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RG0LE_1LF0LG_1LA---_0RB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_229_19 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_0RF0LE_1LA0LG_1RC1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_229_20 : ~halts (TM_from_str "1RB1LD_1RC1LF_1RD0RC_1LA0LE_---1RB_1LB0LG_1LF0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_229_21 : ~halts (TM_from_str "1RB1LD_1RC1RG_0RD1RC_1RE1LA_1LF1RE_0LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_0LD1LC_1LE1RA_1RF1LE_0RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_229_22 : ~halts (TM_from_str "1RB1LE_0LC---_1RD1LC_1RA0RE_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LD1RC_1LA0LE_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_229_23 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LE1LD_1RC1LB_1LA1RG_1RA0RB_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_229_24 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LD1LA_1RB0RD_1LF0LE_1LC1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.
