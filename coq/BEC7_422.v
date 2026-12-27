(* BEC7_422.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 422) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_422_00 : ~halts (TM_from_str "1RB1LB_1RC1LG_1LD---_0LE1LD_1RF0LF_1RG0LA_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_422_01 : ~halts (TM_from_str "1RB1LC_0LA0LB_0RD0RE_1RF1RE_0RC0LG_1LG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0LD0LE_1LF1LE_0LC0RG_1RG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_422_02 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD1LF_1RE1LB_0RB0RE_0LG1LE_0LE---") c0.
Proof. solve_becpos7_vm 1000%N 4%nat C B (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_422_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG0RE_1RB0RA_0RB0LC_0RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_422_04 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LE_1LF1LE_---0LD_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_422_05 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RC_1LA1LF_1RC0RD_1LG---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_422_06 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD1RC_1LE1RB_0RG1LF_0LE0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1LD1LC_1RE1LB_0LG1RF_0RE0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_422_07 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LA_1RF1RE_---0RB_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RA_1LF1LE_---0LB_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_422_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0RC_1LA0LF_1RC1LG_1RG---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_422_09 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LD0LC_1RE0RA_1RF---_0RG1LF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_0RD0RC_1LE0LA_1LF---_0LG1RF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_422_10 : ~halts (TM_from_str "1RB1LC_1RC---_0RD0RA_0LE0RC_0LF0LB_1RD1LG_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_422_11 : ~halts (TM_from_str "1RB1LC_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_422_12 : ~halts (TM_from_str "1RB1LC_1RC1LB_0LD0RC_0RB1LE_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_422_13 : ~halts (TM_from_str "1RB1LC_1RC1RA_1RD0LA_1RE0LF_1LC---_1RG1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_422_14 : ~halts (TM_from_str "1RB1LC_1RC1RE_0RD1RF_0RE---_1LA0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LE_0LD1LF_0LE---_1RA0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_422_15 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LC_1RE1RA_0LF1RG_---1LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LF_0LD0RC_1LE1LA_0RF1LG_---1RG_1RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B C (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_422_16 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LD0LC_0RE0LB_1RF0RE_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RD0RC_0LE0RB_1LF0LE_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_422_17 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RC_1RE0LA_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LC_1LE0RA_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_422_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LF1LC_1RB1LE_1RB1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_422_19 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LG_1LA0LC_1RF0RE_0LC1RB_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_422_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LB0LF_1LG1LE_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_422_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0LE_1LF0LG_1RB1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_422_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_422_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RD0LE_1LF1LG_1RB1LG_---0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_422_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_1LA0LF_---1LE_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
