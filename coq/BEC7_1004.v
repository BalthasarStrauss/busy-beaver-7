(* BEC7_1004.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1004) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1004_00 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RF1RD_1LE0RD_0LE0LC_1RA1LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LF1LD_1RE0LD_0RE0RC_1LA1RG_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1004_01 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RB1LD_1LC0LF_0RG0RA_1LD0LD_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1004_02 : ~halts (TM_from_str "1RB0RC_0RC---_1LD1RA_1LE0RA_1LF1RE_0RG0LF_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_1RD1LA_1RE0LA_1RF1LE_0LG0RF_1RE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1004_03 : ~halts (TM_from_str "1RB0RC_1RC0RB_0LD1LE_1LG1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1004_04 : ~halts (TM_from_str "1RB0RC_1RC0RC_1LD0RA_0LE1LB_1LF1LG_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1004_05 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD1RC_1LE0RG_0LE0LF_1RA1RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_0LD1LC_1RE0LG_0RE0RF_1LA1LD_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1004_06 : ~halts (TM_from_str "1RB0RD_0LC1RA_1RA1LB_0RE---_0RF0LF_1LG0RF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LA_1LA1RB_0LE---_0LF0RF_1RG0LF_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1004_07 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RA1LC_0RE1RD_1LF1RE_0LC0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1LA1RC_0LE1LD_1RF1LE_0RC0RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=0001 *)
Lemma bec7_1004_08 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0RA_0RE0LF_1RG1RC_0LD1LF_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD0LA_0LE0RF_1LG1LC_0RD1RF_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F D [0] [0] [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1004_09 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1RA_1LE0RF_1LG1RF_1RE0RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1LD1LA_1RE0LF_1RG1LF_1LE0LE_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1004_10 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RE_1RF0LE_0RC0LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LE_1LF0RE_0LC0RG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1004_11 : ~halts (TM_from_str "1RB0RD_1LC0LF_0RA0RD_1RD1LE_1LF1RG_0LB---_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RF_0LA0LD_1LD1RE_1RF1LG_0RB---_0LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1004_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LE0LD_0LB0LD_1LF---_1RG1LE_1LA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1004_13 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LA_1LF1LG_---0LG_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1004_14 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1RD_1LF0RF_1LG0LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1004_15 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1004_16 : ~halts (TM_from_str "1RB0RD_1RC1LD_0LA---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0RA---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1004_17 : ~halts (TM_from_str "1RB0RE_0LB1LC_0RC0LD_1LE---_0RF1RG_1RA1RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB1RC_0LC0RD_1RE---_0LF1LG_1LA1LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1004_18 : ~halts (TM_from_str "1RB0RE_0LC0RB_0RD1LD_0LE1LD_1RA0LF_0RD1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1004_19 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD1LB_1RA0LC_0RA0RF_---1RD_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1004_20 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1RD_1RB0RF_1LE1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1LD_1LB0LF_1RE1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1004_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_0LF0RG_1RD---_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_0RF0LG_1LD---_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1004_22 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_1LF0RG_1RF0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_1RF0LG_1LF0LA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1004_23 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0RG_1RA1RF_0RA---_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0LG_1LA1LF_0LA---_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1004_24 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0LC_1RF---_1RA1RG_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0RC_1LF---_1LA1LG_1RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
