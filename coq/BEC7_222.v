(* BEC7_222.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 222) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_222_00 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LE_1LA0RF_0LC1LD_1RD1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RE_1RA0LF_0RC1RD_1LD1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_222_01 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA0LC_1RE0RE_1LF1RE_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LD_1RA0RC_1LE0LE_1RF1LE_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_222_02 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1LE---_0LA0LD_0LG1RF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_222_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RC1RD_1LF1RE_0RB---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LC1LD_1RF1LE_0LB---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_222_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1LC_0LE1RA_1LF---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_222_05 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LA0RD_1RC1RE_1RC---_0LA1LC_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1RA0LD_1LC1LE_1LC---_0RA1RC_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_222_06 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RC_0LE0LA_1LD1LG_1RD1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_222_07 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD0RC_1RB1LE_0LA1LE_1LC1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_222_08 : ~halts (TM_from_str "1RB0LF_1RC1LA_1RD---_1RE1RG_1LA0RD_0LA1LE_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_1LD---_1LE1LG_1RA0LD_0RA1RE_1LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_222_09 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF0RC_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_222_10 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LB0LA_1LG1LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_222_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1RD0LA_0LG1LA_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_222_12 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LC_1RF0LE_0LC1LA_---1RG_1LD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_222_13 : ~halts (TM_from_str "1RB0LG_0LC1LC_0LA1LD_1RE1LD_0LF0RE_0RD1LC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_222_14 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1LD_1LC0LA_0RB0RD_1RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_222_15 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1LG_1LE---_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD1RG_1RE---_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_222_16 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1RF_1LE1RD_1RF0LE_0LA---_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD1LF_1RE1LD_1LF0RE_0RA---_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_222_17 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RE_0LE0RG_1RC1RF_1RC---_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LE_0RE0LG_1LC1LF_1LC---_0RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_222_18 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LA0LD_1RE0LD_0RE0RF_0LB1RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_222_19 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RC0LD_0RB0LE_1RF0RA_1RA---_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G D B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_222_20 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LA1RD_1LE1LD_0RB---_0RB1RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_222_21 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LC_0LE---_1RF1LE_0RA0RF_0LE1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_222_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RA1LE_1RF1LE_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_222_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LF_0RD0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_222_24 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB0RE_0LF1LE_1LD0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
