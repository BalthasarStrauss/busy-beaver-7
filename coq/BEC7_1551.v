(* BEC7_1551.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1551) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1551_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD0LG_0RE0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD0RG_0LE0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1551_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RE0LC_1RF0RE_1RA1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LE0RC_1LF0LE_1LA1LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1551_02 : ~halts (TM_from_str "1RB0RE_1RC0RC_0RD1RG_1RE0LB_1LF1RE_0LA0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LC_0LD1LG_1LE0RB_1RF1LE_0RA0RF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1551_03 : ~halts (TM_from_str "1RB0RE_1RC1RD_1RD0RG_1LA1RB_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_1LD0LG_1RA1LB_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1551_04 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RA1RD_1LE0RG_0LE0LC_---1RG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LA_1LA1LD_1RE0LG_0RE0RC_---1LG_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1551_05 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LG0LD_1LE0RD_1LA1LE_1LE0LC_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1551_06 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD---_1LE1LA_1RF0LC_1RG1LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=10 *)
Lemma bec7_1551_07 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD1RB_1LE1RB_0LB0RF_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD1LB_1RE1LB_0RB0LF_1LG0RD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E B [0] [0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1551_08 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0LF_1LE1LB_1RB0LE_1RG0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0RF_1RE1RB_1LB0RE_1LG0LD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1551_09 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD1RB_0LE1LG_0RF0LD_0RB0RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD1LB_0RE1RG_0LF0RD_0LB0LB_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E D [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1551_10 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1LD_1RA1RA_1RG1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1RD_1LA1LA_1LG1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1551_11 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1RB_1RA0RG_1LD1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1LB_1LA0LG_1RD1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1551_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LB1LE_1RB---_0RC0RG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RB1RE_1LB---_0LC0LG_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1551_13 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1LG---_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1RG---_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1551_14 : ~halts (TM_from_str "1RB0RF_1RC---_0LD1LC_1RE0LC_0RE1RA_0RG1LD_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1551_15 : ~halts (TM_from_str "1RB0RF_1RC1RF_1RD1RG_1LE1RD_1LA0LE_0RA0LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1LD1LG_1RE1LD_1RA0RE_0LA0RD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1551_16 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1RG_0RE0LD_1LF1RA_1LD1RF_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD1LG_0LE0RD_1RF1LA_1RD1LF_1RF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1551_17 : ~halts (TM_from_str "1RB0RG_1LC0LB_---1LD_1RE0LD_0RF1RF_1RF1RA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_---1RD_1LE0RD_0LF1LF_1LF1LA_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1551_18 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RD0LC_1LB1RE_1RA1LF_0RA1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_0LD0RC_1RB1LE_1LA1RF_0LA1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1551_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LB1RE_1RF---_0LG0RC_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_0RB1LE_1LF---_0RG0LC_1LA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_1551_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LB1RD_1RC1LE_---0LF_1LD0LF_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RB1LD_1LC1RE_---0RF_1RD0RF_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F D [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1551_21 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1RE_0RF1LB_1LC0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1RB_1RC0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1551_22 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LC_1RF0LD_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RC_1LF0RD_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1551_23 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LC_0LE1RF_0RD1LE_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1LD0RC_0RE1LF_0LD1RE_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1551_24 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LE0LD_0RB1RB_1RF0LC_1RA---_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_0RE0RD_0LB1LB_1LF0RC_1LA---_0LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.
