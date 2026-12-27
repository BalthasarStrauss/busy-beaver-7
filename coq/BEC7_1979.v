(* BEC7_1979.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1979) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1979_00 : ~halts (TM_from_str "1RB1RC_0LB1LC_1RD0RG_0RF1RE_0LA0RC_1LB0RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RB1RC_1LD0LG_0LF1LE_0RA0LC_1RB0LF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1979_01 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0LF_1LE1LG_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1979_02 : ~halts (TM_from_str "1RB1RC_0RC1RB_1RD0RG_0LE1RD_1LF0RE_0LF1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LB_1LD0LG_0RE1LD_1RF0LE_0RF1RA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1979_03 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RE0RF_1LB1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LE0LF_1RB1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1979_04 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1LE_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1RE_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1979_05 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1LG_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1RG_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1979_06 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_---1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_---1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1979_07 : ~halts (TM_from_str "1RB1RC_1LC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_1RD1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1979_08 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RD1LB_1RE1RD_1LC0RF_0RA1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RB_0LD1RB_1LE1LD_1RC0LF_0LA1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1979_09 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RE0RD_1LB1RD_---1RF_0RG1LA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RB_1LE0LD_1RB1LD_---1LF_0LG1RA_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1979_10 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LC1LD_0RE1LA_0RF1RD_1LB1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LB_0RC1RD_0LE1RA_0LF1LD_1RB1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1979_11 : ~halts (TM_from_str "1RB1RC_1LC1RD_1RG0RD_1RB1LE_0LF0RG_1LB0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LD_1LG0LD_1LB1RE_0RF0LG_1RB0RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1979_12 : ~halts (TM_from_str "1RB1RC_1RC0LA_1RD1RA_1LE0RC_0LA0LF_0LE1LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RA_1LD1LA_1RE0LC_0RA0RF_0RE1RG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1979_13 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RG_0RE1LC_0RF1RE_1LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LG_0LE1RC_0LF1LE_1RG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1979_14 : ~halts (TM_from_str "1RB1RD_0LC---_1RA1LC_1LD0RE_0RF1RE_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_1LA1RC_1RD0LE_0LF1LE_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1979_15 : ~halts (TM_from_str "1RB1RD_0LC0RB_1RA1LD_0LE1LD_1RA0LF_---1LG_1RF1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1979_16 : ~halts (TM_from_str "1RB1RD_0RC1RG_0RD---_1LE0RC_0RA1LF_0LE0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LG_0LD---_1RE0LC_0LA1RF_0RE0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1979_17 : ~halts (TM_from_str "1RB1RD_1LC---_0RF1RA_1LE1RD_1LC0LE_0RG1RC_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0LF1LA_1RE1LD_1RC0RE_0LG1LC_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1979_18 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LD_1RE0LG_1RF0RE_1LB0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RD_1LE0RG_1LF0LE_1RB0RA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1979_19 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RC_0LE1RA_0LG1LF_1LE1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1979_20 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LE1LF_---0LD_1RD1LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1979_21 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1RG0LF_---1LD_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1979_22 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RF_0RG1LE_1RC0LE_1LD---_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0LF_0LG1RE_1LC0RE_1RD---_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1979_23 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RF_1RG1LE_1RC0LE_1RA---_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0LF_1LG1RE_1LC0RE_1LA---_1RG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1979_24 : ~halts (TM_from_str "1RB1RD_1RC1RF_0RD0LA_1LE0RD_0LE1LA_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0LD0RA_1RE0LD_0RE1RA_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
